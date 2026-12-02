import Langlands.MathlibBase
import Langlands.Cohomology.DivisibleSystem.SmoothRationalLimit
import Mathlib.Algebra.Homology.EulerCharacteristic
import WeilConjectures.Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Euler characteristics of bounded finite free cochain complexes under scalar extension

The dimensions of the boundary spaces cancel in the alternating sum. A scalar extension
from a commutative ring to a field preserves the rank of each finite free term.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe uR uK uL v

namespace HomologicalComplex

variable {K : Type uK} [Field K]

/-- For a cochain complex of finite dimensional vector spaces with finitely many nonzero
terms, the Euler characteristics of the complex and its cohomology agree. -/
theorem homologyEulerChar_eq_eulerChar_of_finite_support
    (C : CochainComplex (ModuleCat K) ℤ) [∀ i, FiniteDimensional K (C.X i)]
    (hC : (GradedObject.finrankSupport C.X).Finite) :
    C.homologyEulerChar = C.eulerChar := by
  let r (i : ℤ) : ℤ := Module.finrank K (C.d (i - 1) i).hom.range
  have hr : (Function.support r).Finite := hC.subset fun i hi hzero ↦ hi (by
    simpa [r, show Module.finrank K (C.X i) = 0 from hzero] using
      Submodule.finrank_le (C.d (i - 1) i).hom.range)
  have dim_eq (i : ℤ) :
      (Module.finrank K (C.X i) : ℤ) = Module.finrank K (C.homology i) + r i + r (i + 1) := by
    have : FiniteDimensional K (C.sc' (i - 1) i (i + 1)).X₂ :=
      inferInstanceAs (FiniteDimensional K (C.X i))
    have h := (C.sc' (i - 1) i (i + 1)).finrank_homology_add_finrank_range_add_finrank_range
    change Module.finrank K (C.sc' (i - 1) i (i + 1)).homology +
      Module.finrank K (C.d i (i + 1)).hom.range +
      Module.finrank K (C.d (i - 1) i).hom.range = Module.finrank K (C.X i) at h
    have hhom :=
      (C.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).toLinearEquiv.finrank_eq
    have hnext : r (i + 1) = Module.finrank K (C.d i (i + 1)).hom.range :=
      congrArg (fun j ↦ (Module.finrank K (C.d j (i + 1)).hom.range : ℤ)) (by omega)
    rw [hhom, hnext]
    dsimp only [r]
    omega
  let term (i : ℤ) : ℤ := (i.negOnePow : ℤ) * Module.finrank K (C.X i)
  let boundary (i : ℤ) : ℤ := (i.negOnePow : ℤ) * r i
  have hterm : (Function.support term).Finite := hC.subset fun i hi hzero ↦ hi (by
    simp [term, show Module.finrank K (C.X i) = 0 from hzero])
  have hboundary : (Function.support boundary).Finite := hr.subset fun i hi hzero ↦
    hi (by simp [boundary, show r i = 0 from hzero])
  have hnext : (Function.support fun i ↦ boundary (i + 1)).Finite :=
    hboundary.preimage (Set.injOn_of_injective (add_left_injective (1 : ℤ)))
  change ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank K (C.homology i) = ∑ᶠ i, term i
  calc
    _ = ∑ᶠ i : ℤ, (term i - boundary i + boundary (i + 1)) := by
      apply finsum_congr
      intro i
      simp only [term, boundary, dim_eq i, Int.negOnePow_succ, Units.val_neg]
      ring
    _ = (∑ᶠ i, term i) - (∑ᶠ i, boundary i) + (∑ᶠ i : ℤ, boundary (i + 1)) := by
      rw [finsum_add_distrib ((hterm.union hboundary).subset (Function.support_sub _ _)) hnext,
        finsum_sub_distrib hterm hboundary]
    _ = _ := by
      rw [show (∑ᶠ i : ℤ, boundary (i + 1)) = ∑ᶠ i, boundary i from
        finsum_comp_equiv (f := boundary) (Equiv.addRight (1 : ℤ)), sub_add_cancel]

variable {R : Type uR} [CommRing R] [Nontrivial R]

/-- The terms of a strictly bounded cochain complex have finite rank support. -/
theorem finrankSupport_finite_of_isStrictlyBounded
    (P : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] :
    (GradedObject.finrankSupport P.X).Finite := by
  refine (Set.finite_Icc a b).subset ?_
  intro i hi
  by_contra h
  have hiZero : Limits.IsZero (P.X i) := by
    rcases lt_or_ge i a with hia | hai
    · exact P.isZero_of_isStrictlyGE a i hia
    · exact P.isZero_of_isStrictlyLE b i (lt_of_not_ge fun hib ↦ h ⟨hai, hib⟩)
  let := ModuleCat.subsingleton_of_isZero hiZero
  exact hi (Module.finrank_zero_of_subsingleton (R := R) (M := P.X i))

/-- After extending scalars from a nontrivial commutative ring to a field, the Euler
characteristic of the cohomology is the alternating sum of the ranks of the original terms. -/
theorem homologyEulerChar_extendScalars
    (f : R →+* K) (P : CochainComplex (ModuleCat.{max uK v} R) ℤ)
    [∀ i, Module.Free R (P.X i)] [∀ i, Module.Finite R (P.X i)]
    (hP : (GradedObject.finrankSupport P.X).Finite) :
    (((ModuleCat.extendScalars.{uR, uK, max uK v} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P).homologyEulerChar = P.eulerChar := by
  let Q := ((ModuleCat.extendScalars.{uR, uK, max uK v} f).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P
  let : Algebra R K := f.toAlgebra
  have term_finrank (i : ℤ) : Module.finrank K (Q.X i) = Module.finrank R (P.X i) := by
    change Module.finrank K (K ⊗[R] (P.X i)) = _
    exact Module.finrank_baseChange
  have (i : ℤ) : FiniteDimensional K (Q.X i) := by
    change Module.Finite K (K ⊗[R] (P.X i))
    infer_instance
  have hQ : (GradedObject.finrankSupport Q.X).Finite := by
    simpa only [GradedObject.finrankSupport, term_finrank] using hP
  change Q.homologyEulerChar = P.eulerChar
  rw [homologyEulerChar_eq_eulerChar_of_finite_support Q hQ]
  change ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank K (Q.X i) =
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank R (P.X i)
  exact finsum_congr fun i ↦ by rw [term_finrank]

/-- The cohomology Euler characteristics of two field-valued scalar extensions of the same
bounded finite free complex agree, even when the fields have different characteristics. -/
theorem homologyEulerChar_extendScalars_eq {L : Type uL} [Field L]
    (f : R →+* K) (g : R →+* L) (P : CochainComplex (ModuleCat.{max uK uL v} R) ℤ)
    [∀ i, Module.Free R (P.X i)] [∀ i, Module.Finite R (P.X i)]
    (hP : (GradedObject.finrankSupport P.X).Finite) :
    (((ModuleCat.extendScalars.{uR, uK, max uK uL v} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P).homologyEulerChar =
    (((ModuleCat.extendScalars.{uR, uL, max uK uL v} g).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P).homologyEulerChar :=
  (homologyEulerChar_extendScalars.{uR, uK, max uK uL v} f P hP).trans
    (homologyEulerChar_extendScalars.{uR, uL, max uK uL v} g P hP).symm

end HomologicalComplex
