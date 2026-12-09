import Langlands.AbelianScheme.RelativeDualBaseChangeCoherence
import Langlands.AbelianScheme.RelativeIntegralActionUniversal
import Langlands.AlgebraicGeometry.LocalSectionIso
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalDeterminantLocus
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalRosatiLocus

/-! # The compatible prime-local action scheme -/

noncomputable section

open NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.GroupScheme.Cartier Langlands.PrimeLocalIntegers
open Langlands.Scheme.Modules

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)

section Compatibility

variable {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    {B : AbelianScheme S} (P : Prerequisites.{0}) (W : DualWitness B)
    (lam : B ⟶ W.dual P) (a : Dat.integerOrder →+* CategoryTheory.End B)

/-- The two prime-local equations for the localization of an actual integer-order action. -/
def CompatibleIntegerOrderAction : Prop :=
  W.RosatiCompatible P p Dat.orderInvolution (homToHomP p lam)
    (Dat.localizedIntegerOrderAction B a).toRingHom ∧
  Dat.DeterminantCondition s B (Dat.localizedIntegerOrderAction B a)

private theorem localizedAction_determinant_iso
    {B' : AbelianScheme S} (a' : Dat.integerOrder →+* CategoryTheory.End B') (c : B' ≅ B)
    (ha : ∀ x, (a' x).asHom ≫ c.hom = c.hom ≫ (a x).asHom) :
    Dat.DeterminantCondition s B' (Dat.localizedIntegerOrderAction B' a') ↔
      Dat.DeterminantCondition s B (Dat.localizedIntegerOrderAction B a) := by
  rw [Dat.determinantCondition_iff_rescaledOrderDeterminant s B' a'
      Dat.integerOrderBasisLift Dat.integerOrderBasisUnit (Dat.localizedIntegerOrderAction B' a')
      (Dat.localizedIntegerOrderAction_basisLift B' a'),
    Dat.determinantCondition_iff_rescaledOrderDeterminant s B a
      Dat.integerOrderBasisLift Dat.integerOrderBasisUnit (Dat.localizedIntegerOrderAction B a)
      (Dat.localizedIntegerOrderAction_basisLift B a)]
  let cLie (U : S.Opens) := (SheafOfModules.overFunctor S.ringCatSheaf U).mapIso
    ((lieFunctor S).mapIso c)
  have hpoly {U : S.Opens} {I J : Type} [Fintype I] [Fintype J]
      (e' : SheafOfModules.free (R := S.ringCatSheaf.over U) I ≅ B'.Lie.over U)
      (e : SheafOfModules.free (R := S.ringCatSheaf.over U) J ≅ B.Lie.over U)
      (V : Over U) :
      lieSectionDeterminant B' a' e' Dat.integerOrderBasisLift V =
        lieSectionDeterminant B a e Dat.integerOrderBasisLift V := by
    apply localSectionDeterminant_iso_any_chart e' (cLie U) e
    intro k
    let F := SheafOfModules.overFunctor S.ringCatSheaf U
    let x := Dat.integerOrderBasisLift k
    change F.map (lieMap (a' x).asHom) ≫ F.map (lieMap c.hom) =
      F.map (lieMap c.hom) ≫ F.map (lieMap (a x).asHom)
    rw [← F.map_comp, ← F.map_comp, ← lieMap_comp, ← lieMap_comp, ha]
  constructor
  · intro h U I _ e V
    exact (hpoly (e ≪≫ (cLie U).symm) e V).symm.trans (h U I (e ≪≫ (cLie U).symm) V)
  · intro h U I _ e V
    exact (hpoly e (e ≪≫ cLie U) V).trans (h U I (e ≪≫ cLie U) V)

/-- A polarized isomorphism intertwining the integer-order actions preserves both equations. -/
theorem compatibleIntegerOrderAction_iso
    {B' : AbelianScheme S} (W' : DualWitness B') (lam' : B' ⟶ W'.dual P)
    (a' : Dat.integerOrder →+* CategoryTheory.End B') (c : B' ≅ B)
    (ha : ∀ x, (a' x).asHom ≫ c.hom = c.hom ≫ (a x).asHom)
    (hlam : lam' = c.hom ≫ lam ≫ W'.map P W c.hom) :
    Dat.CompatibleIntegerOrderAction s P W' lam' a' ↔
      Dat.CompatibleIntegerOrderAction s P W lam a :=
  and_congr (Dat.rosatiCompatible_localizedIntegerOrderAction_iso P W lam a W' lam' a' c ha hlam)
    (Dat.localizedAction_determinant_iso s a a' c ha)

local notation "rosati" => Dat.primeLocalRosatiLocus P W lam a
local notation "det" => Dat.primeLocalDeterminantLocus s B a
  Dat.integerOrderBasisLift Dat.integerOrderBasisUnit

/-- The intersection of the Rosati and determinant loci of an actual order action. -/
def primeLocalActionConditionLocus : Over S :=
  Over.mk (pullback.fst (rosati).hom (det).hom ≫ (rosati).hom)

instance primeLocalActionConditionLocus_isClosedImmersion :
    IsClosedImmersion (Dat.primeLocalActionConditionLocus s P W lam a).hom := by
  change IsClosedImmersion (pullback.fst (rosati).hom (det).hom ≫ (rosati).hom)
  infer_instance

/-- On every scheme test the intersection enforces both conditions on the pulled-back action. -/
theorem primeLocalActionConditionLocus_nonempty_iff (T : Over S) :
    Nonempty (T ⟶ Dat.primeLocalActionConditionLocus s P W lam a) ↔
      Dat.CompatibleIntegerOrderAction (T.hom ≫ s) P (W.pullback P T.hom)
        (W.pullbackMap P T.hom (W.pullback P T.hom) lam) (baseChangeOrderAction T.hom B a) := by
  rw [CompatibleIntegerOrderAction, baseChangeOrderAction, ← Dat.localizedIntegerOrderAction_baseChange,
    ← Dat.primeLocalRosatiLocus_nonempty_iff P W lam a T,
    ← Dat.primeLocalDeterminantLocus_nonempty_iff s B a Dat.integerOrderBasisLift
      Dat.integerOrderBasisUnit (Dat.localizedIntegerOrderAction B a)
      (Dat.localizedIntegerOrderAction_basisLift B a) T]
  constructor
  · rintro ⟨f⟩
    exact ⟨⟨Over.homMk (f.left ≫ pullback.fst (rosati).hom (det).hom)
        (by rw [Category.assoc]; exact Over.w f)⟩,
      ⟨Over.homMk (f.left ≫ pullback.snd (rosati).hom (det).hom) (by
        rw [Category.assoc, ← pullback.condition]
        exact Over.w f)⟩⟩
  · rintro ⟨⟨f⟩, ⟨g⟩⟩
    refine ⟨Over.homMk (pullback.lift f.left g.left ((Over.w f).trans (Over.w g).symm)) ?_⟩
    change pullback.lift f.left g.left _ ≫
      (pullback.fst (rosati).hom (det).hom ≫ (rosati).hom) = T.hom
    rw [pullback.lift_fst_assoc, Over.w f]

end Compatibility

section Relative

variable {S : Scheme.{0}} [IsLocallyNoetherian S]
    (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    {B : AbelianScheme S} (P : Prerequisites.{0}) (W : DualWitness B)
    (lam : B ⟶ W.dual P)
    (R : Over S) [LocallyOfFiniteType R.hom] [IsSeparated R.hom]
    (e : (locallyNoetherianTestInclusion S).op ⋙
        relativeHomFunctor B.toCommGroupScheme B.toCommGroupScheme ⋙
          forget AddCommGrpCat.{0} ≅
      (locallyNoetherianTestInclusion S).op ⋙ yoneda.obj R)

local notation "raw" => (relativeIntegralActionLocusTest R B Dat.integerOrderBasis e).obj
local notation "BU" => (baseChange (raw).hom).obj B
local notation "aU" => relativeIntegralActionUniversal B Dat.integerOrderBasis R e
local notation "WU" => W.pullback P (raw).hom
local notation "lamU" => W.pullbackMap P (raw).hom (WU) lam
local notation "Z₀" => Dat.primeLocalActionConditionLocus ((raw).hom ≫ s) P (WU) (lamU) aU

/-- The compatible actions form a closed subscheme of the scheme of actual order actions. -/
def primeLocalRelativeActionLocus : Over S :=
  Over.mk ((Z₀).hom ≫ (raw).hom)

/-- The inclusion into the scheme of actual order actions. -/
def primeLocalRelativeActionLocusInclusion :
    Dat.primeLocalRelativeActionLocus s P W lam R e ⟶ raw :=
  Over.homMk (Z₀).hom rfl

local notation "inc" => Dat.primeLocalRelativeActionLocusInclusion s P W lam R e

instance primeLocalRelativeActionLocusInclusion_isClosedImmersion : IsClosedImmersion (inc).left :=
  inferInstanceAs (IsClosedImmersion (Z₀).hom)

instance primeLocalRelativeActionLocusInclusion_mono : Mono inc :=
  Over.mono_of_mono_left inc

instance primeLocalRelativeActionLocus_locallyOfFiniteType :
    LocallyOfFiniteType (Dat.primeLocalRelativeActionLocus s P W lam R e).hom := by
  change LocallyOfFiniteType ((Z₀).hom ≫
    (relativeIntegralActionLocus B Dat.integerOrderBasis R e
      (relativeEndomorphismPower_isLocallyNoetherian R)).hom)
  infer_instance

instance primeLocalRelativeActionLocus_isSeparated :
    IsSeparated (Dat.primeLocalRelativeActionLocus s P W lam R e).hom := by
  change IsSeparated ((Z₀).hom ≫
    (relativeIntegralActionLocus B Dat.integerOrderBasis R e
      (relativeEndomorphismPower_isLocallyNoetherian R)).hom)
  infer_instance

instance primeLocalRelativeActionLocus_isLocallyNoetherian :
    IsLocallyNoetherian (Dat.primeLocalRelativeActionLocus s P W lam R e).left :=
  LocallyOfFiniteType.isLocallyNoetherian (Dat.primeLocalRelativeActionLocus s P W lam R e).hom

private theorem primeLocalRelativeActionLocus_factors_iff_pullback {T : Over S} (f : T ⟶ raw) :
    (∃ k : T ⟶ Dat.primeLocalRelativeActionLocus s P W lam R e, k ≫ inc = f) ↔
      Dat.CompatibleIntegerOrderAction (f.left ≫ (raw).hom ≫ s) P ((WU).pullback P f.left)
        ((WU).pullbackMap P f.left ((WU).pullback P f.left) (lamU))
        (baseChangeOrderAction f.left (BU) aU) := by
  refine Iff.trans ?_ (Dat.primeLocalActionConditionLocus_nonempty_iff ((raw).hom ≫ s) P
    (WU) (lamU) aU (Over.mk f.left))
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨Over.homMk k.left (congrArg (fun q : T ⟶ raw => q.left) hk)⟩
  · rintro ⟨k⟩
    have hk : k.left ≫ (Z₀).hom = f.left := Over.w k
    refine ⟨Over.homMk k.left ?_, Over.OverMorphism.ext hk⟩
    change k.left ≫ ((Z₀).hom ≫ (raw).hom) = T.hom
    rw [← Category.assoc, hk, Over.w f]

omit [IsLocallyNoetherian S] in
private theorem pullbackMap_relative_composition {T T' : Over S} (f : T' ⟶ T)
    (WT : DualWitness ((baseChange T.hom).obj B))
    (WD : DualWitness ((baseChange T'.hom).obj B))
    (WS : DualWitness ((baseChange f.left).obj ((baseChange T.hom).obj B))) :
    W.pullbackMap P T'.hom WD lam =
      (relativeBaseChangeComparisonIso B f).hom ≫
        WT.pullbackMap P f.left WS (W.pullbackMap P T.hom WT lam) ≫
          WD.map P WS (relativeBaseChangeComparisonIso B f).hom := by
  obtain ⟨X, b, rfl⟩ := Over.mk_surjective T
  obtain ⟨Y, d, rfl⟩ := Over.mk_surjective T'
  obtain ⟨c, hc, rfl⟩ := Over.homMk_surjective f
  change Y ⟶ X at c
  change c ≫ b = d at hc
  subst d
  rw [relativeBaseChangeComparisonIso_homMk]
  exact W.pullbackMap_comp P b c WT WD WS lam

variable (T : ObjectProperty.FullSubcategory (fun T : Over S => IsLocallyNoetherian T.left))

local notation "classify" => relativeIntegralActionUniversalHomEquiv B Dat.integerOrderBasis R e T
local notation "directWitness" => W.pullback P T.obj.hom
local notation "directCompatible" => Dat.CompatibleIntegerOrderAction (T.obj.hom ≫ s) P
  (directWitness) (W.pullbackMap P T.obj.hom (directWitness) lam)

/-- A raw-action map factors exactly when its action on the direct test family
satisfies Rosati compatibility and the determinant condition. -/
theorem primeLocalRelativeActionLocus_factors_iff (f : T.obj ⟶ raw) :
    (∃ k : T.obj ⟶ Dat.primeLocalRelativeActionLocus s P W lam R e, k ≫ inc = f) ↔
      directCompatible (classify f) := by
  rw [Dat.primeLocalRelativeActionLocus_factors_iff_pullback s P W lam R e f,
    relativeIntegralActionUniversalHomEquiv_apply, ← Category.assoc, Over.w f]
  exact (Dat.compatibleIntegerOrderAction_iso (T.obj.hom ≫ s) P
    ((WU).pullback P f.left) ((WU).pullbackMap P f.left ((WU).pullback P f.left) (lamU))
    (baseChangeOrderAction f.left (BU) aU) (directWitness)
    (W.pullbackMap P T.obj.hom (directWitness) lam) ((relativeEndRestrict B f).comp aU)
    (relativeBaseChangeComparisonIso B f)
    (fun x => relativeEndRestrict_comparison_intertwines B f (aU x))
    (pullbackMap_relative_composition P W lam f (WU) (directWitness) _)).symm

/-- Maps from the original test scheme classify the compatible actual integer-order actions. -/
def primeLocalRelativeActionLocusHomEquiv :
    (T.obj ⟶ Dat.primeLocalRelativeActionLocus s P W lam R e) ≃
      {a : Dat.integerOrder →+* CategoryTheory.End ((baseChange T.obj.hom).obj B) //
        directCompatible a} :=
  Equiv.ofBijective
    (fun k => ⟨classify (k ≫ inc),
      (Dat.primeLocalRelativeActionLocus_factors_iff s P W lam R e T (k ≫ inc)).mp ⟨k, rfl⟩⟩)
    (by
      constructor
      · intro k l h
        apply (cancel_mono inc).mp
        exact (classify).injective (congrArg Subtype.val h)
      · rintro ⟨a, ha⟩
        let f := (classify).symm a
        have hf : directCompatible (classify f) := by simpa only [f, Equiv.apply_symm_apply] using ha
        obtain ⟨k, hk⟩ :=
          (Dat.primeLocalRelativeActionLocus_factors_iff s P W lam R e T f).mpr hf
        exact ⟨k, Subtype.ext ((congrArg (classify) hk).trans ((classify).apply_symm_apply a))⟩)

/-- The classification uses canonical restriction of the universal action. -/
theorem primeLocalRelativeActionLocusHomEquiv_apply
    (k : T.obj ⟶ Dat.primeLocalRelativeActionLocus s P W lam R e) :
    (Dat.primeLocalRelativeActionLocusHomEquiv s P W lam R e T k).val =
      (relativeEndRestrict B (k ≫ inc)).comp aU :=
  relativeIntegralActionUniversalHomEquiv_apply B Dat.integerOrderBasis R e T (k ≫ inc)

/-- The pointwise classification commutes with canonical restriction on tests. -/
theorem primeLocalRelativeActionLocusHomEquiv_comp
    {T' : ObjectProperty.FullSubcategory (fun U : Over S => IsLocallyNoetherian U.left)}
    (f : T ⟶ T') (k : T'.obj ⟶ Dat.primeLocalRelativeActionLocus s P W lam R e) :
    (Dat.primeLocalRelativeActionLocusHomEquiv s P W lam R e T (f.hom ≫ k)).val =
      (relativeEndRestrict B f.hom).comp
        (Dat.primeLocalRelativeActionLocusHomEquiv s P W lam R e T' k).val := by
  change classify ((f.hom ≫ k) ≫ inc) = (relativeEndRestrict B f.hom).comp
    (relativeIntegralActionUniversalHomEquiv B Dat.integerOrderBasis R e T' (k ≫ inc))
  rw [Category.assoc]
  exact relativeIntegralActionLocusHomEquiv_comp B Dat.integerOrderBasis R e
    (relativeEndomorphismPower_isLocallyNoetherian R) f (k ≫ inc)

end Relative

#print axioms localizedAction_determinant_iso
#print axioms compatibleIntegerOrderAction_iso
#print axioms primeLocalActionConditionLocus_isClosedImmersion
#print axioms primeLocalActionConditionLocus_nonempty_iff
#print axioms primeLocalRelativeActionLocusInclusion_isClosedImmersion
#print axioms primeLocalRelativeActionLocusInclusion_mono
#print axioms primeLocalRelativeActionLocus_locallyOfFiniteType
#print axioms primeLocalRelativeActionLocus_isSeparated
#print axioms primeLocalRelativeActionLocus_isLocallyNoetherian
#print axioms primeLocalRelativeActionLocus_factors_iff_pullback
#print axioms pullbackMap_relative_composition
#print axioms primeLocalRelativeActionLocus_factors_iff
#print axioms primeLocalRelativeActionLocusHomEquiv_apply
#print axioms primeLocalRelativeActionLocusHomEquiv_comp
#print axioms compatibleIntegerOrderAction_iso

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
