import Langlands.Endoscopy.Weighted.FacetGradeKernelLieInputs
import Langlands.Endoscopy.Weighted.FacetFixerSteps

/-! # Comparing grade-kernel and Lie lattice indices along one direction -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u

/-- Along an invariant direction separating the weights in the residue field,
compare two positions with no reversal of shifted grid values. The indices
inside the grade kernel and strict lattice at the second position are equal. -/
def GradeKernelStepIndexStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v v' : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → ∀ (hr : C.Realizes t) (hv : t.Position v) (hv' : t.Position v')
      (f : C.Coordinates) (e : ℕ), 0 < e → f.Gridded e → NoCrossing R e v v' →
    f.gradeKernel (fun d => hr.leading_range d hv' f) ≤ C.fixer v →
    ∀ (c : D.X →ₗ[ℤ] ℤ) (δ : ℚ), 0 < δ → (∀ τ χ, c (t.weight τ χ) = c χ) →
    SeparatesWeights R (ringChar k) c →
    (∀ a : R, v' (D.datum.root a) - v (D.datum.root a) = δ * c (D.datum.root a)) →
    (f.gradeKernel (fun d => hr.leading_range d hv f)).relIndex
      (f.gradeKernel (fun d => hr.leading_range d hv' f)) =
    (f.strict v 0).relIndex (f.strict v' 0)

end Langlands.Endoscopy.Weighted.Facet
