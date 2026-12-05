import Langlands.Cohomology.ArtinComparison.BoundedCoveringEtale
import Langlands.Cohomology.ArtinComparison.ComplexAffineFibrePoints
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Complex fibres of a finite algebraization of a covering -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open scoped BigOperators TensorProduct

namespace Langlands.Cohomology.ArtinComparison

private theorem complexPiEval_bijective (F : Type*) [Finite F] :
    Function.Bijective (Pi.evalAlgHom ℂ (fun _ : F => ℂ)) := by
  classical
  let := Fintype.ofFinite F
  constructor
  · intro i j h
    by_contra hij
    have hji : j ≠ i := fun e => hij e.symm
    have he := AlgHom.congr_fun h (Pi.single i (1 : ℂ))
    change (Pi.single i (1 : ℂ) : F → ℂ) i = (Pi.single i (1 : ℂ) : F → ℂ) j at he
    simp [Pi.single_eq_of_ne hji] at he
  · intro φ
    have hone : (∑ i : F, Pi.single i (1 : ℂ)) = (1 : F → ℂ) := by
      funext i
      rw [Finset.sum_apply]
      exact Fintype.sum_pi_single i (fun _ : F => (1 : ℂ))
    have hsome : ∃ i : F, φ (Pi.single i 1) ≠ 0 := by
      by_contra! h
      have hzero : (∑ i : F, φ (Pi.single i 1)) = 0 :=
        Finset.sum_eq_zero fun i _ => h i
      rw [← map_sum, hone, map_one] at hzero
      exact one_ne_zero hzero
    obtain ⟨i, hi⟩ := hsome
    refine ⟨i, AlgHom.ext fun f => ?_⟩
    change f i = φ f
    have hmul : algebraMap ℂ (F → ℂ) (f i) * Pi.single i 1 = f * Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst j
        rfl
      · simp [Pi.single_eq_of_ne hj]
    apply mul_right_cancel₀ hi
    simpa only [map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply] using congrArg φ hmul

variable {X Y R : Over (Spec (.of ℂ))}
variable {j : X ⟶ R} [IsOpenImmersion j.left]
variable {T : TopCat} {π : T ⟶ complexPoints X}
variable {q : Y ⟶ X} [IsAffineHom q.left]

local notation "complexMap" => CategoryTheory.Functor.map (schemePointTopCatFunctor ℂ ℂ)

/-- The point of the algebraization over a sheet of the covering is the character
given by evaluation on that sheet. -/
def boundedCoveringComplexFibreEquiv
    (hπ : IsCoveringMap π) (hs : Function.Surjective π)
    (hf : ∀ x, Finite {t : T // π t = x})
    (comparison : FiniteGAGAComparison (boundedCoveringSheafScalar j π) j q)
    {U : X.left.Opens} (hU : IsAffineOpen U) (x : complexZariskiOpen X U) :
    {t : T // π t = x.1} ≃ {y : complexPoints Y // complexMap q y = x.1} := by
  let F := {t : T // coveringAmbientMap j π t = complexMap j x.1}
  let coverEquiv := boundedCoveringAmbientFibreEquiv (j := j) (π := π) x.1
  letI : Finite F := by
    let := hf x.1
    exact Finite.of_injective _ coverEquiv.injective
  letI := complexSectionAlgebra X U
  letI := (q.left.app U).hom.toAlgebra
  letI := (complexSectionEvaluate x).toRingHom.toAlgebra
  let fibreComparison := (comparison.fibreEquiv U hU x).trans
    (boundedCoveringFibreEquiv hπ hs hf x.1)
  let evalEquiv := Equiv.ofBijective _ (complexPiEval_bijective F)
  exact coverEquiv.symm.trans (evalEquiv.trans
    ((fibreComparison.symm.arrowCongr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ)).trans
      (complexAffineFibreCharacterEquiv q hU x).symm))

theorem boundedCoveringComplexFibreEquiv_eval
    (hπ : IsCoveringMap π) (hs : Function.Surjective π)
    (hf : ∀ x, Finite {t : T // π t = x})
    (comparison : FiniteGAGAComparison (boundedCoveringSheafScalar j π) j q)
    {U : X.left.Opens} (hU : IsAffineOpen U) (x : complexZariskiOpen X U)
    (t : {t : T // π t = x.1}) (b : Γ(Y.left, q.left ⁻¹ᵁ U)) :
    complexLocalValue Y (q.left ⁻¹ᵁ U) b
        (boundedCoveringComplexFibreEquiv hπ hs hf comparison hU x t).1 =
      boundedCoveringEvaluate ⟨complexMap j x.1, complexZariskiOpen_map_mem_image j x⟩
        ((boundedCoveringAmbientFibreEquiv (j := j) (π := π) x.1).symm t)
        (comparison.sectionMap U b) := by
  let := complexSectionAlgebra X U
  let := (q.left.app U).hom.toAlgebra
  let := (complexSectionEvaluate x).toRingHom.toAlgebra
  rw [← complexAffineFibreCharacterEquiv_apply q hU x]
  unfold boundedCoveringComplexFibreEquiv
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.ofBijective_apply]
  change boundedCoveringFibreEquiv hπ hs hf x.1
    (comparison.fibreEquiv U hU x (1 ⊗ₜ[Γ(X.left, U)] b)) _ = _
  rw [comparison.fibreEquiv_tmul]
  exact boundedCoveringFibreEquiv_apply_germ hπ hs hf x.1
    (complexZariskiOpen_map_mem_image j x) _ _

end Langlands.Cohomology.ArtinComparison
