import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LocalTermsSwan
import WeilConjectures.SixFunctors.ProEtale.Adic.SubobjectStalk

/-!
# Invariance of the Swan conductor of a lisse sheaf under isomorphism
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The pullback of an isomorphism of lisse sheaves, as an isomorphism of lisse sheaves. -/
def lisseUpperStarMapIso {X Y : Scheme.{u}} (f : X ⟶ Y) {F G : ProEtale.LisseSheaf ℓ Y}
    (e : F ≅ G) : F.upperStar ℓ f ≅ G.upperStar ℓ f :=
  ObjectProperty.isoMk _ (((f)^*ᵃ[ℓ]).mapIso ((ObjectProperty.ι _).mapIso e))

variable (C : Scheme.{u}) [IsIntegral C] (U : C.Opens) [Nonempty U] (W : C.Opens) [Nonempty W]
  (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))

/-- Isomorphic lisse sheaves have equivalent local monodromies at every place. -/
def boundaryMonodromyEquivOfIso {F G : ProEtale.LisseSheaf ℓ U} (e : F ≅ G) :
    FiniteRepresentation.Equiv (boundaryMonodromy C U ℓ W F Q) (boundaryMonodromy C U ℓ W G Q) :=
  FiniteRepresentation.equivOfIso
    ((fieldMonodromyFunctor ℓ (placeDecompositionField C W Q)
      (SeparableClosure C.functionField)).mapIso (lisseUpperStarMapIso _ e))

/-- The local monodromy of a lisse sheaf whose underlying `ℓ`-adic sheaf is zero is a
representation on the zero space. -/
theorem subsingleton_boundaryMonodromy {F : ProEtale.LisseSheaf ℓ U} (hF : IsZero F.obj) :
    Subsingleton (boundaryMonodromy C U ℓ W F Q) := by
  have h₁ : IsZero ((henselianPoint C U W Q)^*ᵃ[ℓ].obj F.obj) := Functor.map_isZero _ hF
  have h₂ := Functor.map_isZero (ProEtale.adicStalkFunctor ℓ
    (fieldGeometricPoint (placeDecompositionField C W Q) (SeparableClosure C.functionField)) ⋙
      WeilCoefficients.toModuleCat ℓ) h₁
  exact ModuleCat.isZero_iff_subsingleton.mp h₂

variable {C W Q}

/-- **The Swan conductor of a lisse sheaf is invariant under isomorphism.** -/
theorem completionSwan_eq_of_iso (D : PlaceCompletionDatum C W Q) {F G : ProEtale.LisseSheaf ℓ U}
    (e : F ≅ G) : completionSwan U ℓ F D = completionSwan U ℓ G D :=
  ladicSwan_eq_of_equiv _ (boundaryMonodromyEquivOfIso C U W Q e)

/-- The Swan conductor of a lisse sheaf whose underlying `ℓ`-adic sheaf is zero vanishes. -/
theorem completionSwan_eq_zero (D : PlaceCompletionDatum C W Q) {F : ProEtale.LisseSheaf ℓ U}
    (hF : IsZero F.obj) : completionSwan U ℓ F D = 0 :=
  have := subsingleton_boundaryMonodromy C U W Q hF
  ladicSwan_eq_zero_of_subsingleton _ _

variable {U}

/-- **The point Swan conductor of a lisse sheaf is invariant under isomorphism.** -/
theorem lissePointSwan_eq_of_iso {F G : ProEtale.LisseSheaf ℓ U} (e : F ≅ G) (z : C) :
    lissePointSwan C ℓ U F z = lissePointSwan C ℓ U G z := by
  unfold lissePointSwan
  split_ifs
  · exact completionSwan_eq_of_iso U _ e
  · rfl

/-- The point Swan conductor of a lisse sheaf whose underlying `ℓ`-adic sheaf is zero
vanishes. -/
theorem lissePointSwan_eq_zero {F : ProEtale.LisseSheaf ℓ U} (hF : IsZero F.obj) (z : C) :
    lissePointSwan C ℓ U F z = 0 := by
  unfold lissePointSwan
  split_ifs
  · exact completionSwan_eq_zero U _ hF
  · rfl

end Langlands.Henniart.Laumon
