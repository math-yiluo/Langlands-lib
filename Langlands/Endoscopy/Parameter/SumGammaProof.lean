import Langlands.Endoscopy.Parameter.SumGamma
import Langlands.Correspondence.ArithmeticEpsilonDirectSum
import Langlands.Correspondence.AssemblyDual
import Langlands.LocalFactor.WeilDeligneEulerSum
import Langlands.VirtualRepresentation.ExactMackey

/-! # Local factors of block-diagonal sums of L-parameters -/

noncomputable section

universe u v

namespace Langlands.LocalFactor.CommonClosureWeilDeligne
open CommonClosure CommonClosureSpectral VirtualRepresentation
open WeilDeligneRepresentation

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {r : ℕ}

/-- The quotient correction splits for any finite family, including an empty one. -/
theorem quotientValue_directSum (A : Fin r → Pair.{u,v} F E) (Φ : GeometricFrobenius F E)
    (s : ℂ) : quotientValue F E (directSum A) Φ s = ∏ i, quotientValue F E (A i) Φ s := by
  induction r with
  | zero =>
    rw [Fin.prod_univ_zero]
    apply quotientValue_eq_one_of_monodromy_zero
    apply LinearMap.ext
    intro x
    apply (WeilDeligne.directSumCoord A).injective
    exact funext (fun i => Fin.elim0 i)
  | succ r ih =>
    rw [quotientValue_eq_of_equiv F E (directSumSuccEquiv A), quotientValue_sum,
      ih, Fin.prod_univ_succ]

/-- An equivalence to a sum computes the underlying exact class without any
choice of filtration on the original representation. -/
theorem underlyingClass_of_equiv_directSum (A : Pair.{u,v} F E) (B : Fin r → Pair.{u,v} F E)
    (hA : A.toFiniteRepresentation.IsContinuous) (hB : ∀ i, (B i).toFiniteRepresentation.IsContinuous)
    (f : WeilDeligneRepresentation.Equiv A (directSum B)) :
    underlyingClass F E A hA = ∑ i, underlyingClass F E (B i) (hB i) := by
  unfold underlyingClass
  apply ExactGrothendieckGroup.ofRepresentation_eq_sum_of_equiv_pi _ _
    (f.representationEquiv.toLinearEquiv.trans (WeilDeligne.directSumCoord B))
  intro g x i
  exact congrArg (fun y => WeilDeligne.directSumCoord B y i)
    (LinearMap.congr_fun (f.representationEquiv.isIntertwining' g) x)

end Langlands.LocalFactor.CommonClosureWeilDeligne

namespace Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne WeilDeligneRepresentation

/-- The pointwise reciprocal Euler factors split even where a denominator vanishes. -/
theorem pairL_directSum {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    {r : ℕ} (A : Fin r → Pair.{u,v} F E) (Φ : GeometricFrobenius F E) (s : ℂ) :
    pairL F E (directSum A) Φ s = ∏ i, pairL F E (A i) Φ s := by
  have h := WeilDeligne.eulerPolynomial_directSum A (inertia F E) Φ.val
  unfold WeilDeligne.eulerPolynomial at h
  simp only [pairL, weilDeligneL, spectralL, spectralReciprocal, spectralDenominator, h,
    Polynomial.eval_prod, Finset.prod_inv_distrib]

end Langlands.Endoscopy.LocalFactor

namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open Langlands.Endoscopy.LocalFactor WeilDeligneRepresentation

section Blocks

variable {N r : ℕ} {n : Fin r → ℕ}

/-- The rows of the intertwiner indexed by a single block give a rectangular
intertwiner into that block. -/
private theorem blockRows (e : (Σ i, Fin (n i)) ≃ Fin N) (g a : Matrix (Fin N) (Fin N) ℂ)
    (b : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (h : g * a = Matrix.reindex e e (Matrix.blockDiagonal' b) * g) (i : Fin r) :
    g.submatrix (fun k => e ⟨i, k⟩) id * a = b i * g.submatrix (fun k => e ⟨i, k⟩) id := by
  ext k j
  change (g * a) (e ⟨i, k⟩) j = _
  rw [h, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.blockDiagonal'_apply_eq, Matrix.mul_apply, id_eq]
  · intro l _ hli
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hli), zero_mul, Finset.sum_const_zero]
  · simp

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    (φ : LRep nonarchimedean (weilSubgroup F E) N)
    (φs : ∀ i, LRep nonarchimedean (weilSubgroup F E) (n i))
    (e : (Σ i, Fin (n i)) ≃ Fin N) (g : ComplexGL N)
    (hg : ∀ t : weilSubgroup F E × SL₂, g.val * (φ.val t).val =
      Matrix.reindex e e (Matrix.blockDiagonal' fun i => ((φs i).val t).val) * g.val)

include hg in
/-- The geometric pair splits by the same coordinates as the original parameter. -/
theorem geometricPair_isIsomorphic_directSum :
    IsIsomorphic (geometricPair.{u,v} F E φ)
      (directSum fun i => geometricPair.{u,v} F E (φs i)) := by
  let P (i : Fin r) := g.val.submatrix (fun k => e ⟨i, k⟩) id
  have hp (t : weilSubgroup F E × SL₂) (i : Fin r) :
      P i * (φ.val t).val = ((φs i).val t).val * P i :=
    blockRows e g.val _ (fun j => ((φs j).val t).val) (hg t) i
  have hN (i : Fin r) : P i * deligneMonodromy φ = deligneMonodromy (φs i) * P i := by
    simpa only [one_smul] using deligneMonodromy_intertwine φ (φs i) (P i) 1 (by
      intro z
      rw [one_mul]
      exact hp (deligneIn nonarchimedean _ (deligneRoot z)) i)
  -- After multiplication by g, gather the coordinates into the blocks indexed by e.
  let S : ULift.{max u v} (Fin N → ℂ) ≃ₗ[ℂ] (∀ i, ULift.{max u v} (Fin (n i) → ℂ)) :=
    { toFun := fun x i => ⟨fun k => x.down (e ⟨i, k⟩)⟩
      invFun := fun y => ⟨fun k => (y (e.symm k).1).down (e.symm k).2⟩
      left_inv := by intro x; apply ULift.ext; funext k; simp
      right_inv := by
        intro y
        funext i
        apply ULift.ext
        funext k
        exact congrArg (fun a : Σ i, Fin (n i) => (y a.1).down a.2) (e.symm_apply_apply ⟨i, k⟩)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let T := (LinearMap.GeneralLinearGroup.toLinearEquiv
    (Units.map (wdCoordinates.{max u v} N).toMonoidHom g)).trans S
  let B (i) := geometricPair.{u,v} F E (φs i)
  let D := WeilDeligne.directSumCoord B
  let f : geometricPair.{u,v} F E φ ≃ₗ[ℂ] directSum B := T.trans D.symm
  refine ⟨⟨Representation.Equiv.mk f ?_, ?_⟩⟩
  · intro w
    apply LinearMap.ext
    intro (x : ULift.{max u v} (Fin N → ℂ))
    apply D.injective
    funext i
    apply ULift.ext
    change (P i).mulVec ((φ.val (w, (geometricNorm F E).diagonal w)).val.mulVec x.down) =
      ((φs i).val (w, (geometricNorm F E).diagonal w)).val.mulVec ((P i).mulVec x.down)
    rw [Matrix.mulVec_mulVec, hp, Matrix.mulVec_mulVec]
  · apply LinearMap.ext
    intro (x : ULift.{max u v} (Fin N → ℂ))
    apply D.injective
    funext i
    apply ULift.ext
    change (P i).mulVec ((deligneMonodromy φ).mulVec x.down) =
      (deligneMonodromy (φs i)).mulVec ((P i).mulVec x.down)
    rw [Matrix.mulVec_mulVec, hN, Matrix.mulVec_mulVec]

include hg in
/-- Duality transports the block decomposition to the Artin-convention pairs. -/
theorem artinFactorPair_isIsomorphic_directSum :
    IsIsomorphic (artinFactorPair.{u,v} F E φ)
      (directSum fun i => artinFactorPair.{u,v} F E (φs i)) := by
  obtain ⟨f⟩ := geometricPair_isIsomorphic_directSum.{u,v} F E φ φs e g hg
  exact ⟨(WeilDeligneRepresentation.dualEquiv f.symm).trans
    (Correspondence.AssemblyDual.dualDirectSumEquiv fun i => geometricPair F E (φs i))⟩

end Blocks

private theorem deligneValue_sum {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    (e : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{u,v} F)
    (hε : NonabelianSystem.IsSystem F e ε) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    {r : ℕ} (x : Fin r → Virtual.{u,v} F E) (s : ℂ) :
    conditionalDeligneValue F e ε hε E ψ μ (∑ i, x i) s =
      ∏ i, conditionalDeligneValue F e ε hε E ψ μ (x i) s := by
  let L := NonabelianSystem.valueAddHom F ε hε.2.1 E ψ μ
  unfold conditionalDeligneValue
  rw [map_sum]
  exact congrArg Additive.toMul (map_sum L (fun i => virtualTwist F E s (x i)) Finset.univ)

/-- Both pointwise product identities for a simultaneous block decomposition. -/
theorem sumGamma : SumGammaStatement.{u,v} := by
  intro p _ F E N r φ n φs e g hg
  obtain ⟨f⟩ := artinFactorPair_isIsomorphic_directSum.{u,v} F E φ φs e g hg
  have hm (s : ℂ) : monodromyFactor.{u,v} F E φ s = ∏ i, monodromyFactor.{u,v} F E (φs i) s := by
    simp only [monodromyFactor, arthurGamma, pairL_eq_of_equiv F E f,
      quotientValue_eq_of_equiv F E f, pairL_directSum, quotientValue_directSum,
      Units.coe_prod, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  refine ⟨hm, ?_⟩
  intro ψ μ s
  have hc := underlyingClass_of_equiv_directSum F E (artinFactorPair.{u,v} F E φ)
    (fun i => artinFactorPair.{u,v} F E (φs i)) (artinFactorPair_continuous F E φ)
    (fun i => artinFactorPair_continuous F E (φs i)) f
  simp only [normalizedGamma_factor, hm, hc, deligneValue_sum, Units.coe_prod, Finset.prod_mul_distrib]

end Langlands.Endoscopy.Parameter
