import Langlands.Shimura.Coefficients.Algebraic
import Langlands.Shimura.Coefficients.RegularHighestWeight
import Langlands.Shimura.Unitary.SimilitudeScalarProduct
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RepresentationTheory.Irreducible

/-! # The scalar weight of an absolutely irreducible algebraic coefficient -/

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Module.End Polynomial

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

private theorem diagonalPoints_scalar {S : Type} [Field S] [Algebra K S]
    (σ : AlgebraInvolution K A) (t : Kˣ) :
    σ.diagonalPoints S (σ.scalarSimilitude t) =
      (σ.baseChange S).scalarSimilitude (Units.map (algebraMap K S).toMonoidHom t) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (Algebra.TensorProduct.includeRight : A →ₐ[K] S ⊗[K] A)
        (algebraMap K A (t : K)) = algebraMap S (S ⊗[K] A) (algebraMap K S (t : K))
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K S]
  · exact map_pow (Units.map (algebraMap K S).toMonoidHom) t 2

private theorem prod_weight_pow {G I : Type*} [CommGroup G]
    (t : G) (s : Finset I) (μ : I → ℤ) :
    (∏ i ∈ s, t ^ μ i) = t ^ (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-- The weight of the scalar similitudes on a regular highest-weight line is the
weight on the entire absolutely irreducible coefficient. -/
theorem exists_rationalAction_scalarWeight [Nontrivial A] {W : Type}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {σ : AlgebraInvolution K A}
    (ρ : σ.AlgebraicRepresentation W) {n : ℕ} (hwt : IsRegularHighestWeight n ρ)
    (hirr : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K)))) :
    ∃ w : ℤ, ∀ (g : σ.similitudes) (t : Kˣ),
      (g.1.1 : A) = algebraMap K A t →
      ∀ x : W, ρ.rationalAction g x = ((t : K) ^ w) • x := by
  classical
  obtain ⟨S, _, _, _, I, _, chart, v, μ, m, -, hv, htorus, -, -⟩ := hwt
  let w : ℤ := 2 * m + ∑ i, ∑ j, μ i j
  refine ⟨w, ?_⟩
  intro g t hg x
  have hg' : g = σ.scalarSimilitude t := by
    apply Subtype.ext
    apply Prod.ext
    · exact Units.ext hg
    · apply Units.ext
      apply (algebraMap K A).injective
      have h := (σ.mem_similitudes_iff g.val).mp g.property
      change algebraMap K A (g.val.2 : K) = algebraMap K A ((t ^ 2 : Kˣ) : K)
      exact h.symm.trans (by simp [hg, pow_two])
  subst g
  let α : K := (t : K) ^ w
  let T : Module.End K W := (ρ.rationalAction (σ.scalarSimilitude t)).toLinearMap
  let tS := Units.map (algebraMap K S).toMonoidHom t
  have hdiag (i : I) :
      chart.equiv ((σ.diagonalPoints S (σ.scalarSimilitude t)).1.1 : S ⊗[K] A) i =
        Matrix.diagonal (fun _ => (tS : S)) := by
    rw [diagonalPoints_scalar]
    change chart.equiv (algebraMap S (S ⊗[K] A) (tS : S)) i = _
    rw [AlgEquiv.commutes, Pi.algebraMap_apply, Matrix.algebraMap_eq_diagonal]
    rfl
  have hTv : T.baseChange S v = (algebraMap K S α) • v := by
    have h := htorus (σ.diagonalPoints S (σ.scalarSimilitude t)) (fun _ _ => tS) hdiag
    rw [ρ.act_diagonalPoints, diagonalPoints_multiplier, multiplier_scalarSimilitude, map_pow] at h
    change T.baseChange S v = _
    refine h.trans ?_
    have hpow : (tS ^ 2) ^ m * (∏ i, ∏ j, tS ^ μ i j) = tS ^ w := by
      simp only [w, zpow_add, zpow_mul, zpow_ofNat, ← prod_weight_pow]
    change ((↑((tS ^ 2) ^ m * (∏ i, ∏ j, tS ^ μ i j)) : S) • v) =
      (algebraMap K S α) • v
    rw [hpow, Units.val_zpow_eq_zpow_val]
    dsimp only [α]
    rw [map_zpow₀]
    rfl
  have hRoot : T.charpoly.IsRoot α := by
    have hvect : HasEigenvector (T.baseChange S) (algebraMap K S α) v :=
      ⟨mem_eigenspace_iff.mpr hTv, hv⟩
    have h := (hasEigenvalue_iff_isRoot_charpoly _ _).mp (hasEigenvalue_of_hasEigenvector hvect)
    rw [Polynomial.IsRoot, LinearMap.charpoly_baseChange, Polynomial.eval_map_apply,
      map_eq_zero_iff _ (algebraMap K S).injective] at h
    exact h
  let Kbar := AlgebraicClosure K
  let Tbar : Module.End Kbar (Kbar ⊗[K] W) := T.baseChange Kbar
  let αbar := algebraMap K Kbar α
  let R : Representation Kbar (σ.Points Kbar) (Kbar ⊗[K] W) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act Kbar)
  let : R.IsIrreducible := hirr
  have hcentral (y : σ.Points Kbar) : Commute Tbar (R y) := by
    have hbase : R (σ.diagonalPoints Kbar (σ.scalarSimilitude t)) = Tbar :=
      congrArg LinearEquiv.toLinearMap (ρ.act_diagonalPoints Kbar (σ.scalarSimilitude t))
    rw [← hbase, diagonalPoints_scalar]
    exact ((σ.baseChange Kbar).scalarSimilitude_commute _ y).map R
  let V : Subrepresentation R :=
    ⟨Tbar.eigenspace αbar, fun y z hz => by
      rw [mem_eigenspace_iff] at hz ⊢
      calc
        Tbar (R y z) = R y (Tbar z) := LinearMap.congr_fun (hcentral y).eq z
        _ = αbar • R y z := by rw [hz, map_smul]⟩
  have heig : Tbar.HasEigenvalue αbar := by
    rw [hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot, LinearMap.charpoly_baseChange,
      Polynomial.eval_map_apply]
    rw [show T.charpoly.eval α = 0 from hRoot, map_zero]
  have htop : V = ⊤ := (eq_bot_or_eq_top V).resolve_left fun h =>
    heig (congrArg Subrepresentation.toSubmodule h)
  apply Module.Flat.tensorProduct_mk_injective K W Kbar
  have hx : (1 : Kbar) ⊗ₜ[K] x ∈ Tbar.eigenspace αbar := by
    change (1 : Kbar) ⊗ₜ[K] x ∈ V
    rw [htop]
    change (1 : Kbar) ⊗ₜ[K] x ∈ (⊤ : Submodule Kbar (Kbar ⊗[K] W))
    exact Submodule.mem_top
  have hx' := mem_eigenspace_iff.mp hx
  change Tbar ((1 : Kbar) ⊗ₜ[K] x) = αbar • ((1 : Kbar) ⊗ₜ[K] x) at hx'
  change (1 : Kbar) ⊗ₜ[K] (T x) = (1 : Kbar) ⊗ₜ[K] (α • x)
  rw [TensorProduct.tmul_smul, ← algebraMap_smul Kbar]
  simpa only [LinearMap.baseChange_tmul, one_smul, Tbar, αbar] using hx'

end Langlands.Shimura.AlgebraInvolution
