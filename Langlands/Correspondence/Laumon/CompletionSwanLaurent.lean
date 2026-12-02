import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CompletionSwanTransport
import Langlands.Correspondence.Laumon.FieldMonodromyBaseChange

/-!
# The completion Swan conductor as the Swan conductor of a Laurent series point

For a completion datum `D = (κ, ι₀, ι, φ)` at a place `Q` of `K(C)^sep`, the embedding `ι₀` of the
decomposition field `K_Q` into `κ((t))` gives a point `Spec κ((t)) → Spec K_Q → U` of every
nonempty open `U` of `C`. The isomorphism `φ` identifies the local monodromy at `Q` of a lisse
sheaf `F` on `U`, read on `Gal(κ((t))^sep/κ((t)))`, with the monodromy of the pullback of `F`
to that point, so `completionSwan U ℓ F D` is the Swan conductor of this pullback.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {C : Scheme.{u}} [IsIntegral C] {W : C.Opens} [Nonempty W]
  {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}

/-- The point `Spec κ((t)) → Spec K_Q → U` of a completion datum `D` at `Q`: the spectrum of the
embedding `ι₀ : K_Q → κ((t))` followed by the punctured henselian neighbourhood at `Q`. -/
def PlaceCompletionDatum.laurentPoint (D : PlaceCompletionDatum C W Q) (U : C.Opens)
    [Nonempty U] : Spec (.of (LaurentSeries D.κ)) ⟶ U :=
  Spec.map (CommRingCat.ofHom D.ι₀) ≫ henselianPoint C U W Q

/-- The Laurent series point of a completion datum, followed by the inclusion of `U`, is the
spectrum of the restriction of `ι₀` to `K(C)` followed by the generic point of `C`. -/
theorem PlaceCompletionDatum.laurentPoint_ι (D : PlaceCompletionDatum C W Q) (U : C.Opens)
    [Nonempty U] :
    D.laurentPoint U ≫ U.ι = Spec.map (CommRingCat.ofHom
      (D.ι₀.comp (algebraMap C.functionField (placeDecompositionField C W Q)))) ≫
        C.fromSpecStalk (genericPoint C) := by
  rw [PlaceCompletionDatum.laurentPoint, henselianPoint, Category.assoc, Category.assoc,
    curveGenericPoint_ι, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

variable (U : C.Opens) [Nonempty U] (ℓ : ℕ) [Fact ℓ.Prime]

set_option synthInstance.maxHeartbeats 400000 in
/-- The local monodromy at `Q`, restricted along the isomorphism `φ` of a completion datum, is the
monodromy of the pullback of the sheaf to the Laurent series point of the datum. -/
def boundaryMonodromyLaurentEquiv (F : LisseSheaf ℓ U) (D : PlaceCompletionDatum C W Q) :
    FiniteRepresentation.Equiv
      ((boundaryMonodromy C U ℓ W F Q).restrict D.φ.toMulEquiv.toMonoidHom)
      (fieldMonodromyRepresentation ℓ (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))
        (F.upperStar ℓ (D.laurentPoint U))) := by
  let KQ := placeDecompositionField C W Q
  let LS := LaurentSeries D.κ
  let ΩL := SeparableClosure LS
  let : Algebra KQ LS := D.ι₀.toAlgebra
  let : Algebra KQ ΩL := ((algebraMap LS ΩL).comp D.ι₀).toAlgebra
  have : IsScalarTower KQ LS ΩL := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let i : SeparableClosure C.functionField →ₐ[KQ] ΩL :=
    { D.ι with commutes' := fun a ↦ D.ι_eq a }
  let G := F.upperStar ℓ (henselianPoint C U W Q)
  let e₁ : FiniteRepresentation.Equiv
      ((boundaryMonodromy C U ℓ W F Q).restrict D.φ.toMulEquiv.toMonoidHom)
      (fieldMonodromyRepresentation ℓ LS ΩL
        (G.upperStar ℓ (Spec.map (CommRingCat.ofHom (algebraMap KQ LS))))) := by
    change Representation.Equiv ((fieldMonodromy ℓ KQ _ G).comp D.φ.toMulEquiv.toMonoidHom)
      (fieldMonodromy ℓ LS ΩL (G.upperStar ℓ (Spec.map (CommRingCat.ofHom (algebraMap KQ LS)))))
    refine Representation.Equiv.mk (fieldMonodromyBaseChange (L := LS) (l := ℓ) i G) ?_
    intro g
    exact LinearMap.ext (fieldMonodromyBaseChange_commutes i G (D.φ g) g (D.ι_φ g))
  exact e₁.trans (FiniteRepresentation.equivOfIso ((fieldMonodromyFunctor ℓ LS ΩL).mapIso
    (ObjectProperty.isoMk _ ((adicUpperStarComp ℓ (Spec.map (CommRingCat.ofHom D.ι₀))
      (henselianPoint C U W Q)).app F.obj).symm)))

set_option synthInstance.maxHeartbeats 400000 in
/-- **The completion Swan conductor is computed at the Laurent series point.** For a completion
datum `D` at `Q` with residue field `κ`, `completionSwan U ℓ F D` is Laumon's Swan conductor of
the monodromy of the pullback of `F` to the point `Spec κ((t)) → U` of `D`. -/
theorem completionSwan_eq_ladicSwan_laurentPoint (F : LisseSheaf ℓ U)
    (D : PlaceCompletionDatum C W Q) :
    completionSwan U ℓ F D = ladicSwan (MonoidHom.id _)
      (fieldMonodromyRepresentation ℓ (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))
        (F.upperStar ℓ (D.laurentPoint U))) := by
  rw [completionSwan, ← ladicSwan_comp_mulEquiv _ D.φ.toMulEquiv]
  have h : D.φ.symm.toMulEquiv.toMonoidHom.comp D.φ.toMulEquiv.toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun g ↦ D.φ.symm_apply_apply g
  rw [h]
  exact ladicSwan_eq_of_equiv _ (boundaryMonodromyLaurentEquiv U ℓ F D)

end Langlands.Henniart.Laumon
