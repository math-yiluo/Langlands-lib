import Langlands.Algebra.AdjointCentralizerTransverseAction
import Langlands.Algebra.LieCentralRadicalBaseChange
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Flat.Equalizer

/-! # Scalar extension of adjoint centralizers -/

open Function LieAlgebra Module Polynomial TensorProduct
open scoped TensorProduct

noncomputable section

namespace Langlands.Algebra

section Semisimple

variable {K A M : Type*} [Field K] [Field A] [Algebra K A]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]

omit [FiniteDimensional K M] in
private theorem aeval_baseChange_map (f : End K M) (p : Polynomial K) :
    aeval (f.baseChange A) (p.map (algebraMap K A)) = (aeval f p).baseChange A := by
  let ψ := Module.End.baseChangeHom K A M
  exact (map_aeval_eq_aeval_map
    (φ := algebraMap K A) (ψ := ψ.toRingHom)
    (RingHom.ext fun r ↦ by
      change algebraMap A (End A (A ⊗[K] M)) (algebraMap K A r) = ψ (algebraMap K (End K M) r)
      rw [ψ.commutes]
      exact (IsScalarTower.algebraMap_apply K A (End A (A ⊗[K] M)) r).symm) p f).symm

/-- Semisimplicity descends under a field extension. -/
theorem isSemisimple_of_baseChange (f : End K M) (hf : End.IsSemisimple (f.baseChange A)) :
    f.IsSemisimple := by
  have hinj : Injective (fun g : End K M ↦ g.baseChange A) :=
    LinearMap.baseChangeHom_injective K M A
  have he : RingHom.ker (aeval f).toRingHom =
      Ideal.comap (mapRingHom (algebraMap K A)) (RingHom.ker (aeval (f.baseChange A)).toRingHom) := by
    ext p
    change (aeval f p = 0) ↔ aeval (f.baseChange A) (p.map (algebraMap K A)) = 0
    rw [aeval_baseChange_map, ← LinearMap.baseChange_zero (A := A), hinj.eq_iff]
  have hrad : (RingHom.ker (aeval (R := A) (f.baseChange A)).toRingHom).IsRadical := by
    have h := hf.annihilator_isRadical
    rw [AEval.annihilator_eq_ker_aeval] at h
    exact h
  have hrad' : (Ideal.span {minpoly K f}).IsRadical := by
    rw [span_minpoly_eq_annihilator, AEval.annihilator_eq_ker_aeval]
    change (RingHom.ker (aeval f).toRingHom).IsRadical
    rw [he]
    exact hrad.comap (mapRingHom (algebraMap K A))
  exact End.isSemisimple_of_squarefree_aeval_eq_zero
    ((isRadical_iff_span_singleton.mpr hrad').squarefree (minpoly.ne_zero (.of_finite K f)))
    (minpoly.aeval K f)

/-- Over a perfect field, semisimplicity is preserved by scalar extension. -/
theorem isSemisimple_baseChange [PerfectField K] (f : End K M) (hf : f.IsSemisimple) :
    End.IsSemisimple (f.baseChange A) := by
  have hsep := PerfectField.separable_iff_squarefree.mpr hf.minpoly_squarefree
  apply End.isSemisimple_of_squarefree_aeval_eq_zero
    (hsep.map (f := algebraMap K A)).squarefree
  rw [aeval_baseChange_map, minpoly.aeval, LinearMap.baseChange_zero]

end Semisimple

section Centralizer

variable {K A L : Type*} [Field K] [Field A] [Algebra K A]
  [LieRing L] [LieAlgebra K L] (s : L)

local notation "LC" => A ⊗[K] L
local notation "sC" => TensorProduct.tmul K (1 : A) s
local notation "Z" => adjointCentralizer (K := K) s

private def adjointCentralizerBaseChangeLinearEquiv :
    A ⊗[K] Z ≃ₗ[A] adjointCentralizer (K := A) sC := by
  refine (LinearMap.tensorKerEquiv A A (ad K L s)).trans (LinearEquiv.ofEq _ _ ?_)
  change ((ad K L s).baseChange A).ker = (ad A LC sC).ker
  exact congrArg LinearMap.ker (LieModule.toEnd_baseChange K A L L s).symm

private theorem coe_adjointCentralizerBaseChangeLinearEquiv_apply (x : A ⊗[K] Z) :
    (adjointCentralizerBaseChangeLinearEquiv s x : LC) =
      LieCentralRadical.baseChangeHom (K := A) (Z).incl x := by
  change (LinearMap.tensorKerEquiv A A (ad K L s) x : LC) = _
  exact LinearMap.tensorKer_coe A A (ad K L s) x

/-- The scalar extension of an adjoint centralizer is the centralizer of
the scalar-extended parameter. -/
def adjointCentralizerBaseChangeEquiv :
    A ⊗[K] Z ≃ₗ⁅A⁆ adjointCentralizer (K := A) sC where
  __ := adjointCentralizerBaseChangeLinearEquiv s
  map_lie' {x y} := by
    apply Subtype.ext
    change (adjointCentralizerBaseChangeLinearEquiv s ⁅x, y⁆ : LC) =
      ⁅(adjointCentralizerBaseChangeLinearEquiv s x : LC),
        (adjointCentralizerBaseChangeLinearEquiv s y : LC)⁆
    simp only [coe_adjointCentralizerBaseChangeLinearEquiv_apply, LieHom.map_lie]

@[simp]
theorem coe_adjointCentralizerBaseChangeEquiv_tmul (a : A) (x : Z) :
    (adjointCentralizerBaseChangeEquiv s (a ⊗ₜ[K] x) : LC) = a ⊗ₜ[K] (x : L) := by
  change (adjointCentralizerBaseChangeLinearEquiv s (a ⊗ₜ[K] x) : LC) = _
  rw [coe_adjointCentralizerBaseChangeLinearEquiv_apply, LieCentralRadical.baseChangeHom_tmul]
  rfl

end Centralizer

end Langlands.Algebra
