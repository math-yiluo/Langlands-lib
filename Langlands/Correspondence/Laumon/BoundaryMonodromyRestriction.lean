import Langlands.Correspondence.Laumon.BoundaryMonodromy
import Langlands.Correspondence.Laumon.FieldMonodromyRestriction

/-!
# The local monodromy at a place is the restricted generic monodromy

For an integral scheme `C`, a nonempty open `U`, a lisse sheaf `F` on `U`, an open `W` and a
prime `Q` of the integral closure of `Γ(C, W)` in the separable closure `Ω` of the function
field `K`, the local monodromy `boundaryMonodromy C U ℓ W F Q` is the restriction of the generic
monodromy `genericMonodromy C U ℓ F` along `Ω ≃ₐ[K_Q] Ω → Ω ≃ₐ[K] Ω`, where `K_Q` is the
decomposition field of `Q`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (C : Scheme.{u}) [IsIntegral C] (U : C.Opens) [Nonempty U] (ℓ : ℕ) [Fact ℓ.Prime]
  (W : C.Opens) [Nonempty W]

set_option synthInstance.maxHeartbeats 400000 in
/-- **Restriction.** The local monodromy at a place `Q` is equivalent to the restriction of the
generic monodromy along `Ω ≃ₐ[K_Q] Ω → Ω ≃ₐ[K] Ω`: the pullback of `F` to the punctured
henselian neighbourhood `Spec K_Q → Spec K → U` has the restricted monodromy. -/
def boundaryMonodromyRestrictionEquiv (F : ProEtale.LisseSheaf ℓ U)
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) :
    FiniteRepresentation.Equiv (boundaryMonodromy C U ℓ W F Q)
      (FiniteRepresentation.restrict (AlgEquiv.restrictScalarsHom C.functionField)
        (genericMonodromy C U ℓ F)) :=
  fieldMonodromyCompRestrictionEquiv ℓ C.functionField (placeDecompositionField C W Q)
    (SeparableClosure C.functionField) (curveGenericPoint C U) F

set_option synthInstance.maxHeartbeats 400000 in
/-- **Restriction**, as the first clause of `BoundaryStalkInertiaStatement`. -/
theorem boundaryMonodromy_restriction (F : ProEtale.LisseSheaf ℓ U)
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) :
    Nonempty (FiniteRepresentation.Equiv (boundaryMonodromy C U ℓ W F Q)
      (FiniteRepresentation.restrict (AlgEquiv.restrictScalarsHom C.functionField)
        (genericMonodromy C U ℓ F))) :=
  ⟨boundaryMonodromyRestrictionEquiv C U ℓ W F Q⟩

end Langlands.Henniart.Laumon
