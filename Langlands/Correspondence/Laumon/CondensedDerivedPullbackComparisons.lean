import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.ProfinitePointPullback
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.LowerShriek.Open.BaseChange
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionEssImage
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.BaseChange

/-! # Derived inverse image and extension by zero for condensed coefficients -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace AlgebraicGeometry.ProEtale.CondensedRing

private def extensionExchangeIso
    {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
    {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'}
    {H : C ⥤ C'} {H' : D ⥤ D'} (a : L ⊣ R) (b : L' ⊣ R') (θ : R ⋙ H ≅ H' ⋙ R')
    [IsIso a.unit] (hc : ∀ M, IsIso (b.counit.app (H'.obj (L.obj M)))) :
    H ⋙ L' ≅ L ⋙ H' := by
  have h (M) : IsIso ((Adjunction.exchangeLeft a b θ).app M) := by
    rw [Adjunction.exchangeLeft_app]
    have := hc M
    infer_instance
  have := NatIso.isIso_of_isIso_app (Adjunction.exchangeLeft a b θ)
  exact asIso (Adjunction.exchangeLeft a b θ)

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

private theorem cartesianOpenCounit_isIso
    {U X U' X' : Scheme.{u}} {j : U ⟶ X} {g : X' ⟶ X} {j' : U' ⟶ X'} {g' : U' ⟶ U}
    [IsOpenImmersion j] [IsOpenImmersion j'] (sq : IsPullback g' j' j g)
    (M : Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1}) (condensedRingObj Λ U)) :
    IsIso ((openImmersionLowerShriekUpperStarAdjunction Λ j').counit.app
      ((upperStar Λ g).obj ((openImmersionLowerShriek Λ j).obj M))) := by
  apply (Adjunction.isIso_counit_app_iff_mem_essImage _).2
  apply mem_essImage_openImmersionLowerShriek_of_mem_essImage
  let e := (profinitePointModuleForgetPullbackIso Λ g).app
    ((openImmersionLowerShriek Λ j).obj M) ≪≫
    ((ProEtale.openImmersionLowerShriekBaseChangeIso Ab.{u + 1} sq).app M.X).symm
  exact ⟨_, ⟨e.symm⟩⟩

private def openExtensionPullbackIso
    {U X U' X' : Scheme.{u}} {j : U ⟶ X} {g : X' ⟶ X} {j' : U' ⟶ X'} {g' : U' ⟶ U}
    [IsOpenImmersion j] [IsOpenImmersion j'] (sq : IsPullback g' j' j g) :
    (g')^*⟦Λ⟧ ⋙ (j')_!open⟦Λ⟧ ≅ (j)_!open⟦Λ⟧ ⋙ (g)^*⟦Λ⟧ := by
  let a := openImmersionLowerShriekUpperStarAdjunction Λ j
  let b := openImmersionLowerShriekUpperStarAdjunction Λ j'
  have : IsIso a.unit := a.unit_isIso_of_L_fully_faithful
  exact extensionExchangeIso a b (upperStarSquareComparison Λ sq.toCommSq.flip)
    (cartesianOpenCounit_isIso Λ sq)

/-- Inverse image commutes with extension by zero in a cartesian square of schemes. -/
def derivedOpenExtensionPullbackIso
    {U X U' X' : Scheme.{u}} {j : U ⟶ X} {g : X' ⟶ X} {j' : U' ⟶ X'} {g' : U' ⟶ U}
    [IsOpenImmersion j] [IsOpenImmersion j'] (sq : IsPullback g' j' j g) :
    L((g')^*⟦Λ⟧) ⋙ D((j')_!open⟦Λ⟧) ≅ D((j)_!open⟦Λ⟧) ⋙ L((g)^*⟦Λ⟧) :=
  Functor.isoWhiskerRight (leftDerivedUpperStarIsoMapDerivedCategory Λ g') _ ≪≫
    Functor.mapDerivedCategoryCompIso _ _ ≪≫
    Functor.mapDerivedCategoryNatIso (openExtensionPullbackIso Λ sq) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm ≪≫
    Functor.isoWhiskerLeft _ (leftDerivedUpperStarIsoMapDerivedCategory Λ g).symm

/-- The derived direct image of an isomorphism equals inverse image along its inverse. -/
def derivedLowerStarIsoInversePullback {X Y : Scheme.{u}} (e : X ≅ Y) :
    R((e.hom)_*⟦Λ⟧) ≅ L((e.inv)^*⟦Λ⟧) := by
  let equiv := CategoryTheory.Equivalence.mk L((e.hom)^*⟦Λ⟧) L((e.inv)^*⟦Λ⟧)
    ((leftDerivedUpperStarId Λ Y).symm ≪≫
      eqToIso (congrArg (fun f : Y ⟶ Y ↦ L((f)^*⟦Λ⟧)) e.inv_hom_id.symm) ≪≫
      leftDerivedUpperStarComp Λ e.inv e.hom)
    ((leftDerivedUpperStarComp Λ e.hom e.inv).symm ≪≫
      eqToIso (congrArg (fun f : X ⟶ X ↦ L((f)^*⟦Λ⟧)) e.hom_inv_id) ≪≫
      leftDerivedUpperStarId Λ X)
  exact (derivedUpperStarLowerStarAdjunction Λ e.hom).rightAdjointUniq equiv.toAdjunction

end AlgebraicGeometry.ProEtale.CondensedRing
