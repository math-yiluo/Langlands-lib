import Langlands.Correspondence.Laumon.ArithmeticKummerCoverCohomology
import Langlands.Correspondence.Laumon.ArithmeticKummerHomothety
import Langlands.Correspondence.Laumon.CondensedTrivialCoverRetract
import Langlands.Correspondence.Laumon.ConstructiblePointRetractions
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleAdditive

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ArtinSchreierTrace
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

private def fullSubcategoryRetract {C : Type*} [Category* C] {P : ObjectProperty C}
    {X Y : P.FullSubcategory} (r : Retract X.obj Y.obj) : Retract X Y where
  i := ObjectProperty.homMk r.i
  r := ObjectProperty.homMk r.r
  retract := ObjectProperty.hom_ext _ r.retract

private theorem image_ι_comp_factorThruImage_eq_id {C : Type*} [Category* C] [Abelian C]
    {X : C} {e : X ⟶ X} (h : e ≫ e = e) : image.ι e ≫ factorThruImage e = 𝟙 _ := by
  rw [← cancel_mono (image.ι _), ← cancel_epi (factorThruImage _)]
  simpa only [Category.assoc, image.fac_assoc, image.fac, Category.id_comp] using h

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "U" => fourierPuncturedLine k
local notation "K₀" => boundedConstructibleKummerLine k ℓ n hζ₀
local notation "π" => puncturedKummerCoverProjection k n

private abbrev characterCover := kummerCoverOver (fourierPuncturedLine k).left n (puncturedCoordinate k)
private abbrev puncturedModules := Mod (Sheaf (Scheme.ProEt.topology (U).left) Ab.{u + 1})
  (condensedRingObj 𝐐[ℓ] (U).left)

local notation "Y" => characterCover k n
local notation "S" => DerivedCategory.singleFunctor (puncturedModules k ℓ) 0

private def unliftIndex (n : ℕ) : ULift.{u} (ZMod n) →+ ZMod n where
  toFun a := a.down
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private theorem liftedKummerProjector_eq
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    condensedProjector 𝐐[ℓ] (ULift.{u} (ZMod n)) Y
      (fun a ↦ kummerCoverTranslation (puncturedRootOfUnity_pow k n hζ₀) a.down)
      ((condensedKummerCharacter ℓ χ).compAddMonoidHom (unliftIndex n)) =
      condensedKummerProjector (f := puncturedCoordinate k)
        (puncturedRootOfUnity_pow k n hζ₀) ℓ χ := by
  classical
  unfold condensedKummerProjector condensedProjector
  rw [Fintype.card_ulift]
  exact Fintype.sum_equiv (Equiv.ulift : ULift.{u} (ZMod n) ≃ ZMod n) _ _ (fun _ ↦ rfl)

/-- The constant module is a retract of the Kummer pushforward. -/
def kummerRegularRetract :
    Retract (condensedUnit 𝐐[ℓ] (U).left) (kummerPushforward k ℓ n) := by
  let hζ := puncturedRootOfUnity_pow k n hζ₀
  let hn := kummerExponent_isUnit_section U hζ₀
  let hf := gmCoordinate_isUnit k
  let s : Spec (.of (AlgebraicClosure k)) ⟶ (U).left :=
    puncturedLineOne k (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
  let hp := kummerConstantRoot_isPrimitiveRoot U s hζ₀
  let : IsFinite (Y).hom := (Scheme.kummerFiniteEtale hn hf).property
  let : Etale (Y).hom := (Scheme.kummerFiniteEtale hn hf).obj.prop
  have hs : Function.Surjective (Y).hom.base :=
    (Scheme.EtaleTorsor.kummer (puncturedRootOfUnity k ζ₀) hζ hn hf s hp).surjective.surj
  let σ := (kummerCoverAction (f := puncturedCoordinate k) hζ).comp
    (AddMonoidHom.toMultiplicative (unliftIndex n))
  have hcard : IsUnit (Fintype.card (ULift.{u} (ZMod n)) : MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
    rw [Fintype.card_ulift]
    exact isUnit_kummerCharacterOrder (n := n) ℓ
  exact condensedCoverUnitRetract 𝐐[ℓ] Y hs (ULift.{u} (ZMod n)) σ hcard (by
    intro Ω _ _ p q h
    obtain ⟨a, ha⟩ := kummerCover_exists_translation hζ hn hf s hp p q h
    exact ⟨.up a, ha⟩)

/-- The Kummer character line is the retract defined by its averaging projector. -/
def kummerModuleRetract (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Retract (kummerLine k ℓ n hζ₀ χ) (kummerPushforward k ℓ n) where
  i := image.ι (kummerProjector k ℓ n hζ₀ χ).asHom
  r := factorThruImage (kummerProjector k ℓ n hζ₀ χ).asHom
  retract := image_ι_comp_factorThruImage_eq_id (by
    rw [kummerProjector_eq_condensedKummerProjector]
    exact condensedKummerProjector_idempotent (puncturedRootOfUnity_pow k n hζ₀) ℓ χ)

omit [Fact (ringChar k ≠ ℓ)] in
set_option maxHeartbeats 500000 in
/-- Projection onto a nontrivial Kummer character kills the constant submodule. -/
theorem kummerRetracts_orthogonal (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    (kummerRegularRetract k ℓ n hζ₀).i ≫ (kummerModuleRetract k ℓ n hζ₀ χ).r = 0 := by
  let : CommRing (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := inferInstance
  let hζ := puncturedRootOfUnity_pow k n hζ₀
  have hs : ∑ a : ZMod n, χ (-a) = 0 :=
    (Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ (fun _ ↦ rfl)).trans
      (AddChar.sum_eq_zero_of_ne_one hχ)
  have hs' : ∑ a : ZMod n, condensedKummerCharacter.{u} ℓ χ (-a) = 0 := by
    let c := Profinite.PadicAlgCl.constRingHom.{u} ℓ
    exact (map_sum c (fun a : ZMod n ↦ χ (-a)) Finset.univ).symm.trans
      ((congrArg c hs).trans (map_zero c))
  change condensedCoverUnit 𝐐[ℓ] Y ≫ factorThruImage (kummerProjector k ℓ n hζ₀ χ).asHom = 0
  rw [kummerProjector_eq_condensedKummerProjector, ← liftedKummerProjector_eq k ℓ n hζ₀ χ]
  exact condensedCoverUnit_comp_factorThruImage_eq_zero 𝐐[ℓ] Y (ULift.{u} (ZMod n))
    (fun a ↦ kummerCoverTranslation hζ a.down)
    ((condensedKummerCharacter ℓ χ).compAddMonoidHom (unliftIndex n))
    ((Fintype.sum_equiv (Equiv.ulift : ULift.{u} (ZMod n) ≃ ZMod n) _ _
      (fun _ ↦ rfl)).trans hs')

section BoundedConstructible

variable [Etale (puncturedKummerCoverProjection k n).left]

local notation "P" => boundedConstructibleKummerPushforward k n ℓ

private def boundedConstructibleRegularRetract : Retract (𝟙_ _) P :=
  fullSubcategoryRetract
    ((Retract.ofIso (DerivedCategory.singleFunctorObjUnitIso (puncturedModules k ℓ)).symm).trans
      ((kummerRegularRetract k ℓ n hζ₀).map S))

private def boundedConstructibleKummerRetract (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Retract (K₀ χ) P :=
  fullSubcategoryRetract ((kummerModuleRetract k ℓ n hζ₀ χ).map S)

private theorem boundedConstructibleKummerRetracts_orthogonal
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    (boundedConstructibleRegularRetract k ℓ n hζ₀).i ≫
      (boundedConstructibleKummerRetract k ℓ n hζ₀ χ).r = 0 := by
  apply ObjectProperty.hom_ext
  let e := DerivedCategory.singleFunctorObjUnitIso (puncturedModules k ℓ)
  let r₀ := kummerRegularRetract k ℓ n hζ₀
  let r₁ := kummerModuleRetract k ℓ n hζ₀ χ
  have h : (S).map r₀.i ≫ (S).map r₁.r = 0 :=
    ((S).map_comp _ _).symm.trans
      ((congrArg (S).map (kummerRetracts_orthogonal k ℓ n hζ₀ χ hχ)).trans
        ((S).map_zero _ _))
  change (e.inv ≫ (S).map r₀.i) ≫ (S).map r₁.r = 0
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun v ↦ e.inv ≫ v) h).trans comp_zero)

end BoundedConstructible

set_option maxHeartbeats 500000 in
/-- A nontrivial Kummer character line has zero arithmetic compact cohomology. -/
theorem isZero_arithmeticKummerCompactCohomology
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    IsZero ((boundedConstructibleLowerShriek ℓ (puncturedLineStructure k)).obj (K₀ χ)) := by
  have : Etale (π).left :=
    (Scheme.kummerFiniteEtale (kummerExponent_isUnit_section U hζ₀)
      (gmCoordinate_isUnit k)).obj.prop
  let F := boundedConstructibleLowerShriek ℓ (puncturedLineStructure k)
  let r₀ := boundedConstructibleRegularRetract k ℓ n hζ₀
  let r₁ := boundedConstructibleKummerRetract k ℓ n hζ₀ χ
  let e := puncturedKummerCompactPushforwardIso k n ℓ
  let f := (r₀.map F).i ≫ e.inv
  let hf : IsSplitMono f := ⟨⟨e.hom ≫ (r₀.map F).r, by
    dsimp only [f]
    rw [Category.assoc, e.inv_hom_id_assoc, (r₀.map F).retract]⟩⟩
  have : IsIso f := (@constructiblePointSplitMonoIso ℓ _ k _ _ f hf).isIso_hom
  have he : f ≫ e.hom = (r₀.map F).i := by
    dsimp only [f]
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  have : IsIso (r₀.map F).i := he ▸ inferInstanceAs (IsIso (f ≫ e.hom))
  have h : (r₀.map F).i ≫ (r₁.map F).r = 0 := by
    change F.map r₀.i ≫ F.map r₁.r = 0
    rw [← F.map_comp, boundedConstructibleKummerRetracts_orthogonal k ℓ n hζ₀ χ hχ, F.map_zero]
  have hr : (r₁.map F).r = 0 :=
    (cancel_epi (r₀.map F).i).mp (h.trans comp_zero.symm)
  rw [IsZero.iff_id_eq_zero, ← (r₁.map F).retract, hr, comp_zero]

end Langlands.Henniart.Laumon
