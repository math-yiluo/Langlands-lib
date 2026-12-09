import Langlands.Representation.RealReductive.CartanRegularLieAlgebra
import Langlands.Representation.RealReductive.CartanSubgroupStatement
import Langlands.Representation.RealReductive.LieAlgebraConjugationSlice
import Mathlib.Topology.Algebra.MvPolynomial

/-! # The dimension of a Cartan subalgebra -/

noncomputable section

set_option autoImplicit false

open LieAlgebra LieSubalgebra Module Set

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

private theorem dense_realPolynomial_nonvanishing {ι : Type*} (p : MvPolynomial ι ℝ)
    {b : ι → ℝ} (hb : p.eval b ≠ 0) : Dense {a | p.eval a ≠ 0} := by
  intro a
  let l (t : ℝ) (i : ι) := a i + t * (b i - a i)
  let q := p.eval₂ Polynomial.C (fun i => Polynomial.C (a i) +
    Polynomial.X * Polynomial.C (b i - a i))
  have hq (t : ℝ) : q.eval t = p.eval (l t) := by
    change (p.eval₂ Polynomial.C _).eval t = _
    rw [MvPolynomial.polynomial_eval_eval₂]
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ :=
      RingHom.ext fun r => by simp
    have hl : (fun i => Polynomial.eval t
        (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i))) = l t := by
      funext i
      simp [l]
    rw [hC, hl]
    rfl
  have hqne : q ≠ 0 := by
    intro he
    have hh := hq 1
    rw [he, Polynomial.eval_zero] at hh
    have h1 : l 1 = b := by funext i; simp [l]
    exact hb (h1 ▸ hh.symm)
  let Z : Set ℝ := {t | q.IsRoot t}
  have hZ : Z.Countable := (Polynomial.finite_setOfPred_isRoot hqne).countable
  have ht : (0 : ℝ) ∈ closure Zᶜ := (hZ.dense_compl ℝ) 0
  have hcont : Continuous l := continuous_pi fun _ => continuous_const.add
    (continuous_id.mul continuous_const)
  have he := mem_closure_image hcont.continuousAt ht
  have h0 : l 0 = a := by funext i; simp [l]
  rw [h0] at he
  apply closure_mono ?_ he
  rintro _ ⟨t, htr, rfl⟩
  exact fun hp => htr ((hq t).trans hp)

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra regular set defined by the lowest generically nonzero coefficient
of the adjoint characteristic polynomial. -/
def lieRegularSet : Set R.lieAlgebra :=
  {X | LieAlgebra.IsRegular ℝ X}

private def lieRegularPolynomial : MvPolynomial (Fin (finrank ℝ R.lieAlgebra)) ℝ :=
  (LinearMap.polyCharpoly (ad ℝ R.lieAlgebra).toLinearMap
    (Module.finBasis ℝ R.lieAlgebra)).coeff (LieAlgebra.rank ℝ R.lieAlgebra)

private theorem lieRegularSet_eq :
    R.lieRegularSet = (Module.finBasis ℝ R.lieAlgebra).equivFun ⁻¹'
      {t | R.lieRegularPolynomial.eval t ≠ 0} := by
  let b := Module.finBasis ℝ R.lieAlgebra
  ext X
  change LieAlgebra.IsRegular ℝ X ↔ R.lieRegularPolynomial.eval (b.equivFun X) ≠ 0
  rw [Basis.equivFun_apply]
  exact LieAlgebra.isRegular_iff_coeff_polyCharpoly_rank_ne_zero ℝ b X

theorem isOpen_lieRegularSet : IsOpen R.lieRegularSet := by
  let b := Module.finBasis ℝ R.lieAlgebra
  rw [R.lieRegularSet_eq]
  exact (isOpen_ne_fun R.lieRegularPolynomial.continuous_eval continuous_const).preimage
    b.equivFun.toContinuousLinearEquiv.continuous

theorem dense_lieRegularSet : Dense R.lieRegularSet := by
  let b := Module.finBasis ℝ R.lieAlgebra
  obtain ⟨X, hX⟩ := LieAlgebra.exists_isRegular ℝ R.lieAlgebra
  have hx : R.lieRegularPolynomial.eval (b.repr X) ≠ 0 :=
    (LieAlgebra.isRegular_iff_coeff_polyCharpoly_rank_ne_zero ℝ b X).mp hX
  rw [R.lieRegularSet_eq]
  exact (dense_realPolynomial_nonvanishing _ hx).preimage
    b.equivFun.toContinuousLinearEquiv.isOpenMap

/-- A Cartan subalgebra has the dimension of a minimal Engel subalgebra. -/
theorem finrank_cartan_eq_rank {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) : finrank ℝ h = LieAlgebra.rank ℝ R.lieAlgebra := by
  obtain ⟨X, hX⟩ := R.cartanRegularElements_nonempty hh
  have hc := R.isCompl_range_ad_of_mem_cartanRegularElements hh hX
  have hk := R.ker_ad_eq_of_mem_cartanRegularElements hh hX
  have hc' : IsCompl (LinearMap.range (ad ℝ R.lieAlgebra X)) (LinearMap.ker (ad ℝ R.lieAlgebra X)) :=
    hk.symm ▸ hc
  obtain ⟨e, h0, he⟩ := R.exists_lieAlgebraConjugationSlice_chart X hc'
  obtain ⟨Y, hYe, hYr⟩ := R.dense_lieRegularSet.inter_open_nonempty e.target e.open_target
    ⟨e 0, e.map_source h0⟩
  let z := e.symm Y
  let g := R.exp (-(z.1 : R.lieAlgebra))
  let X' : R.lieAlgebra := X + z.2
  have hY : R.adjoint g X' = Y :=
    (he (e.map_target hYe)).symm.trans (e.right_inv hYe)
  have hX' : X' ∈ h := by
    have hz : (z.2 : R.lieAlgebra) ∈ h.toSubmodule := hk ▸ z.2.property
    exact h.add_mem hX.1 hz
  have hle : (R.conjSubalgebra g h).toSubmodule ≤ (engel ℝ Y).toSubmodule := by
    rintro _ ⟨Z, hZ, rfl⟩
    change R.adjoint g Z ∈ engel ℝ Y
    rw [mem_engel_iff]
    let : IsLieAbelian h := R.isLieAbelian_of_isCartanSubalgebra hh
    have hXZ : ⁅X', Z⁆ = 0 :=
      congrArg (fun U : h => (U : R.lieAlgebra)) (trivial_lie_zero h h ⟨X', hX'⟩ ⟨Z, hZ⟩)
    refine ⟨1, ?_⟩
    rw [pow_one]
    change ⁅Y, R.adjoint g Z⁆ = 0
    rw [← hY, ← R.adjoint_lie, hXZ, map_zero]
  have hdim := (h.equivMapOfInjective _ (R.adjointLie g).injective).toLinearEquiv.finrank_eq
  apply le_antisymm ?_ (hX.2 ▸ LieAlgebra.rank_le_finrank_engel ℝ X)
  calc
    finrank ℝ h = finrank ℝ (R.conjSubalgebra g h) := hdim
    _ ≤ finrank ℝ (engel ℝ Y) := Submodule.finrank_mono hle
    _ = LieAlgebra.rank ℝ R.lieAlgebra := (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℝ Y).mp hYr

/-- A Cartan element whose Engel subalgebra is the Cartan is Lie regular. -/
theorem mem_lieRegularSet_of_mem_cartanRegularElements {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) {X : R.lieAlgebra} (hX : X ∈ R.cartanRegularElements h) :
    X ∈ R.lieRegularSet := by
  apply (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℝ X).mpr
  rw [hX.2, R.finrank_cartan_eq_rank hh]

end Langlands.RealReductive.RealReductiveGroup
