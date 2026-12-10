import Langlands.AbelianScheme.RelativeDualBaseChangeCoherence
import Langlands.AbelianScheme.RelativeIntegralActionUniversal
import Langlands.AbelianScheme.RelativeLieDeterminantLocus
import Langlands.AbelianScheme.PolarizedFiniteLevel.RelativeRosatiLocus
import Langlands.AlgebraicGeometry.LocalSectionIso
import Langlands.Shimura.PEL.ReflexSectionPullback
import Langlands.Shimura.PEL.HarrisKottwitzIntegralGlobalDeterminant

/-! # The compatible action scheme of the Harris order over `S`-integers -/

noncomputable section

open NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.GroupScheme.Cartier
open Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀))
    {T₀ : Finset (Global.FinitePlace K)}
    (f : MvPolynomial (D.IntegralBasisIndex C) ((T₀ : Set (Global.FinitePlace K)).integer K))

local notation "𝔒" => D.harrisHodgePELIntegralOrder C
local notation "𝓡" => ((T₀ : Set (Global.FinitePlace K)).integer K)

section Compatibility

variable {S : Scheme.{0}}
    (s : S ⟶ Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))
    {B : AbelianScheme S} (P : Prerequisites.{0}) (W : DualWitness B)
    (lam : B ⟶ W.dual P) (a : D.harrisHodgePELIntegralOrder C →+* CategoryTheory.End B)

/-- The two conditions of Kottwitz's moduli problem on an actual action of the Harris order over
a scheme over the `T₀`-integers of `K`: compatibility with the Rosati involution of `lam`, and
the determinant condition on the Lie algebra for the integral basis of the order with the
polynomial `f`. -/
def GlobalCompatibleAction : Prop :=
  (∀ x : 𝔒, (a (D.harrisHodgePELIntegralInvolution C x)).asHom ≫ lam =
      lam ≫ W.map P W (a x).asHom) ∧
    LieDeterminantCondition B a (fun k => D.harrisHodgePELIntegralBasis C k)
      (MvPolynomial.map (secHom s ⊤).hom f)

private theorem rosati_iso
    {B' : AbelianScheme S} (W' : DualWitness B') (lam' : B' ⟶ W'.dual P)
    (a' : 𝔒 →+* CategoryTheory.End B') (c : B' ≅ B)
    (ha : ∀ x, (a' x).asHom ≫ c.hom = c.hom ≫ (a x).asHom)
    (hlam : lam' = c.hom ≫ lam ≫ W'.map P W c.hom) :
    (∀ x : 𝔒, (a' (D.harrisHodgePELIntegralInvolution C x)).asHom ≫ lam' =
        lam' ≫ W'.map P W' (a' x).asHom) ↔
      ∀ x : 𝔒, (a (D.harrisHodgePELIntegralInvolution C x)).asHom ≫ lam =
        lam ≫ W.map P W (a x).asHom := by
  apply forall_congr'
  intro x
  let d := W'.mapIso P W c
  have hd : W.map P W (a x).asHom ≫ d.hom = d.hom ≫ W'.map P W' (a' x).asHom := by
    have h := congrArg (W'.map P W) (ha x)
    change W'.map P W ((a' x).asHom ≫ c.hom) = W'.map P W (c.hom ≫ (a x).asHom) at h
    rw [DualWitness.map_comp P W' W' W, DualWitness.map_comp P W' W W] at h
    exact h.symm
  have hl : (a' (D.harrisHodgePELIntegralInvolution C x)).asHom ≫ lam' =
      (c.hom ≫ ((a (D.harrisHodgePELIntegralInvolution C x)).asHom ≫ lam)) ≫ d.hom := by
    rw [hlam]
    simpa only [d, DualWitness.mapIso, Category.assoc] using
      congrArg (fun f => f ≫ lam ≫ d.hom) (ha (D.harrisHodgePELIntegralInvolution C x))
  have hr : lam' ≫ W'.map P W' (a' x).asHom =
      (c.hom ≫ (lam ≫ W.map P W (a x).asHom)) ≫ d.hom := by
    rw [hlam]
    simpa only [d, DualWitness.mapIso, Category.assoc] using
      congrArg (fun f => c.hom ≫ lam ≫ f) hd.symm
  rw [hl, hr]
  exact (cancel_mono d.hom).trans (cancel_epi c.hom)

private theorem determinant_iso
    {B' : AbelianScheme S} (a' : 𝔒 →+* CategoryTheory.End B') (c : B' ≅ B)
    (ha : ∀ x, (a' x).asHom ≫ c.hom = c.hom ≫ (a x).asHom) :
    LieDeterminantCondition B' a' (fun k => D.harrisHodgePELIntegralBasis C k)
        (MvPolynomial.map (secHom s ⊤).hom f) ↔
      LieDeterminantCondition B a (fun k => D.harrisHodgePELIntegralBasis C k)
        (MvPolynomial.map (secHom s ⊤).hom f) := by
  let cLie (U : S.Opens) := (SheafOfModules.overFunctor S.ringCatSheaf U).mapIso
    ((lieFunctor S).mapIso c)
  have hpoly {U : S.Opens} {I J : Type} [Fintype I] [Fintype J]
      (e' : SheafOfModules.free (R := S.ringCatSheaf.over U) I ≅ B'.Lie.over U)
      (e : SheafOfModules.free (R := S.ringCatSheaf.over U) J ≅ B.Lie.over U)
      (V : Over U) :
      lieSectionDeterminant B' a' e' (fun k => D.harrisHodgePELIntegralBasis C k) V =
        lieSectionDeterminant B a e (fun k => D.harrisHodgePELIntegralBasis C k) V := by
    apply localSectionDeterminant_iso_any_chart e' (cLie U) e
    intro k
    let F := SheafOfModules.overFunctor S.ringCatSheaf U
    let x := D.harrisHodgePELIntegralBasis C k
    change F.map (lieMap (a' x).asHom) ≫ F.map (lieMap c.hom) =
      F.map (lieMap c.hom) ≫ F.map (lieMap (a x).asHom)
    rw [← F.map_comp, ← F.map_comp, ← lieMap_comp, ← lieMap_comp, ha]
  constructor
  · intro h U I _ e V
    exact (hpoly (e ≪≫ (cLie U).symm) e V).symm.trans (h U I (e ≪≫ (cLie U).symm) V)
  · intro h U I _ e V
    exact (hpoly e (e ≪≫ cLie U) V).trans (h U I (e ≪≫ cLie U) V)

/-- A polarized isomorphism intertwining the actions of the Harris order preserves both
conditions. -/
theorem globalCompatibleAction_iso
    {B' : AbelianScheme S} (W' : DualWitness B') (lam' : B' ⟶ W'.dual P)
    (a' : 𝔒 →+* CategoryTheory.End B') (c : B' ≅ B)
    (ha : ∀ x, (a' x).asHom ≫ c.hom = c.hom ≫ (a x).asHom)
    (hlam : lam' = c.hom ≫ lam ≫ W'.map P W c.hom) :
    D.GlobalCompatibleAction C f s P W' lam' a' ↔ D.GlobalCompatibleAction C f s P W lam a :=
  and_congr (rosati_iso D C P W lam a W' lam' a' c ha hlam) (determinant_iso D C f s a a' c ha)

local notation "rosati" => relativeRosatiLocus P W lam (D.harrisHodgePELIntegralBasis C)
  (D.harrisHodgePELIntegralInvolution C).linear.toAddMonoidHom a
local notation "det" => relativeLieDeterminantLocus B a
  (fun k => D.harrisHodgePELIntegralBasis C k) (MvPolynomial.map (secHom s ⊤).hom f)

/-- The intersection of the Rosati and determinant loci of an actual action of the Harris
order. -/
def globalActionConditionLocus : Over S :=
  Over.mk (pullback.fst (rosati).hom (det).hom ≫ (rosati).hom)

instance globalActionConditionLocus_isClosedImmersion :
    IsClosedImmersion (D.globalActionConditionLocus C f s P W lam a).hom := by
  change IsClosedImmersion (pullback.fst (rosati).hom (det).hom ≫ (rosati).hom)
  infer_instance

private theorem map_secHom_pullback (T : Over S) :
    MvPolynomial.map T.hom.appTop.hom (MvPolynomial.map (secHom s ⊤).hom f) =
      MvPolynomial.map (secHom (T.hom ≫ s) ⊤).hom f := by
  have happ : T.hom.appLE ⊤ ⊤ le_top = T.hom.appTop :=
    Scheme.Hom.appLE_eq_app T.hom (U := ⊤)
  rw [MvPolynomial.map_map, ← CommRingCat.hom_comp, ← happ, secHom_comp_appLE]

/-- On every scheme test the intersection enforces both conditions on the pulled-back
action. -/
theorem globalActionConditionLocus_nonempty_iff (T : Over S) :
    Nonempty (T ⟶ D.globalActionConditionLocus C f s P W lam a) ↔
      D.GlobalCompatibleAction C f (T.hom ≫ s) P (W.pullback P T.hom)
        (W.pullbackMap P T.hom (W.pullback P T.hom) lam) (baseChangeOrderAction T.hom B a) := by
  have hR := relativeRosatiLocus_nonempty_iff P W lam (D.harrisHodgePELIntegralBasis C)
    (D.harrisHodgePELIntegralInvolution C).linear.toAddMonoidHom a T
  have hD := relativeLieDeterminantLocus_nonempty_iff B a
    (fun k => D.harrisHodgePELIntegralBasis C k) (MvPolynomial.map (secHom s ⊤).hom f) T
  rw [map_secHom_pullback D C f s T] at hD
  rw [GlobalCompatibleAction, ← hD]
  refine Iff.trans ?_ (and_congr_left' hR)
  constructor
  · rintro ⟨g⟩
    exact ⟨⟨Over.homMk (g.left ≫ pullback.fst (rosati).hom (det).hom)
        (by rw [Category.assoc]; exact Over.w g)⟩,
      ⟨Over.homMk (g.left ≫ pullback.snd (rosati).hom (det).hom) (by
        rw [Category.assoc, ← pullback.condition]
        exact Over.w g)⟩⟩
  · rintro ⟨⟨g⟩, ⟨g'⟩⟩
    refine ⟨Over.homMk (pullback.lift g.left g'.left ((Over.w g).trans (Over.w g').symm)) ?_⟩
    change pullback.lift g.left g'.left _ ≫
      (pullback.fst (rosati).hom (det).hom ≫ (rosati).hom) = T.hom
    rw [pullback.lift_fst_assoc, Over.w g]

end Compatibility

section Relative

variable {S : Scheme.{0}} [IsLocallyNoetherian S]
    (s : S ⟶ Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))
    {B : AbelianScheme S} (P : Prerequisites.{0}) (W : DualWitness B)
    (lam : B ⟶ W.dual P)
    (R : Over S) [LocallyOfFiniteType R.hom] [IsSeparated R.hom]
    (e : (locallyNoetherianTestInclusion S).op ⋙
        relativeHomFunctor B.toCommGroupScheme B.toCommGroupScheme ⋙
          forget AddCommGrpCat.{0} ≅
      (locallyNoetherianTestInclusion S).op ⋙ yoneda.obj R)

local notation "raw" => (relativeIntegralActionLocusTest R B (D.harrisHodgePELIntegralBasis C) e).obj
local notation "BU" => (baseChange (raw).hom).obj B
local notation "aU" => relativeIntegralActionUniversal B (D.harrisHodgePELIntegralBasis C) R e
local notation "WU" => W.pullback P (raw).hom
local notation "lamU" => W.pullbackMap P (raw).hom (WU) lam
local notation "Z₀" => D.globalActionConditionLocus C f ((raw).hom ≫ s) P (WU) (lamU) aU

/-- The compatible actions form a closed subscheme of the scheme of actual actions of the Harris
order. -/
def globalRelativeActionLocus : Over S :=
  Over.mk ((Z₀).hom ≫ (raw).hom)

/-- The inclusion into the scheme of actual actions. -/
def globalRelativeActionLocusInclusion :
    D.globalRelativeActionLocus C f s P W lam R e ⟶ raw :=
  Over.homMk (Z₀).hom rfl

local notation "inc" => D.globalRelativeActionLocusInclusion C f s P W lam R e

instance globalRelativeActionLocusInclusion_isClosedImmersion : IsClosedImmersion (inc).left :=
  inferInstanceAs (IsClosedImmersion (Z₀).hom)

instance globalRelativeActionLocusInclusion_mono : Mono inc :=
  Over.mono_of_mono_left inc

instance globalRelativeActionLocus_locallyOfFiniteType :
    LocallyOfFiniteType (D.globalRelativeActionLocus C f s P W lam R e).hom := by
  change LocallyOfFiniteType ((Z₀).hom ≫
    (relativeIntegralActionLocus B (D.harrisHodgePELIntegralBasis C) R e
      (relativeEndomorphismPower_isLocallyNoetherian R)).hom)
  infer_instance

instance globalRelativeActionLocus_isSeparated :
    IsSeparated (D.globalRelativeActionLocus C f s P W lam R e).hom := by
  change IsSeparated ((Z₀).hom ≫
    (relativeIntegralActionLocus B (D.harrisHodgePELIntegralBasis C) R e
      (relativeEndomorphismPower_isLocallyNoetherian R)).hom)
  infer_instance

instance globalRelativeActionLocus_isLocallyNoetherian :
    IsLocallyNoetherian (D.globalRelativeActionLocus C f s P W lam R e).left :=
  LocallyOfFiniteType.isLocallyNoetherian (D.globalRelativeActionLocus C f s P W lam R e).hom

private theorem globalRelativeActionLocus_factors_iff_pullback {T : Over S} (g : T ⟶ raw) :
    (∃ k : T ⟶ D.globalRelativeActionLocus C f s P W lam R e, k ≫ inc = g) ↔
      D.GlobalCompatibleAction C f (g.left ≫ (raw).hom ≫ s) P ((WU).pullback P g.left)
        ((WU).pullbackMap P g.left ((WU).pullback P g.left) (lamU))
        (baseChangeOrderAction g.left (BU) aU) := by
  refine Iff.trans ?_ (D.globalActionConditionLocus_nonempty_iff C f ((raw).hom ≫ s) P
    (WU) (lamU) aU (Over.mk g.left))
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨Over.homMk k.left (congrArg (fun q : T ⟶ raw => q.left) hk)⟩
  · rintro ⟨k⟩
    have hk : k.left ≫ (Z₀).hom = g.left := Over.w k
    refine ⟨Over.homMk k.left ?_, Over.OverMorphism.ext hk⟩
    change k.left ≫ ((Z₀).hom ≫ (raw).hom) = T.hom
    rw [← Category.assoc, hk, Over.w g]

omit [IsLocallyNoetherian S] in
private theorem pullbackMap_relative_composition {T T' : Over S} (g : T' ⟶ T)
    (WT : DualWitness ((baseChange T.hom).obj B))
    (WD : DualWitness ((baseChange T'.hom).obj B))
    (WS : DualWitness ((baseChange g.left).obj ((baseChange T.hom).obj B))) :
    W.pullbackMap P T'.hom WD lam =
      (relativeBaseChangeComparisonIso B g).hom ≫
        WT.pullbackMap P g.left WS (W.pullbackMap P T.hom WT lam) ≫
          WD.map P WS (relativeBaseChangeComparisonIso B g).hom := by
  obtain ⟨X, b, rfl⟩ := Over.mk_surjective T
  obtain ⟨Y, d, rfl⟩ := Over.mk_surjective T'
  obtain ⟨c, hc, rfl⟩ := Over.homMk_surjective g
  change Y ⟶ X at c
  change c ≫ b = d at hc
  subst d
  rw [relativeBaseChangeComparisonIso_homMk]
  exact W.pullbackMap_comp P b c WT WD WS lam

variable (T : ObjectProperty.FullSubcategory (fun T : Over S => IsLocallyNoetherian T.left))

local notation "classify" =>
  relativeIntegralActionUniversalHomEquiv B (D.harrisHodgePELIntegralBasis C) R e T
local notation "directWitness" => W.pullback P T.obj.hom
local notation "directCompatible" => D.GlobalCompatibleAction C f (T.obj.hom ≫ s) P
  (directWitness) (W.pullbackMap P T.obj.hom (directWitness) lam)

/-- A raw-action map factors exactly when its action on the direct test family satisfies
Rosati compatibility and the determinant condition. -/
theorem globalRelativeActionLocus_factors_iff (g : T.obj ⟶ raw) :
    (∃ k : T.obj ⟶ D.globalRelativeActionLocus C f s P W lam R e, k ≫ inc = g) ↔
      directCompatible (classify g) := by
  rw [globalRelativeActionLocus_factors_iff_pullback D C f s P W lam R e g,
    relativeIntegralActionUniversalHomEquiv_apply, ← Category.assoc, Over.w g]
  exact (D.globalCompatibleAction_iso C f (T.obj.hom ≫ s) P
    ((WU).pullback P g.left) ((WU).pullbackMap P g.left ((WU).pullback P g.left) (lamU))
    (baseChangeOrderAction g.left (BU) aU) (directWitness)
    (W.pullbackMap P T.obj.hom (directWitness) lam) ((relativeEndRestrict B g).comp aU)
    (relativeBaseChangeComparisonIso B g)
    (fun x => relativeEndRestrict_comparison_intertwines B g (aU x))
    (pullbackMap_relative_composition P W lam g (WU) (directWitness) _)).symm

/-- Maps from a locally Noetherian test scheme classify the compatible actual actions of the
Harris order on the pulled-back abelian scheme. -/
def globalRelativeActionLocusHomEquiv :
    (T.obj ⟶ D.globalRelativeActionLocus C f s P W lam R e) ≃
      {a : 𝔒 →+* CategoryTheory.End ((baseChange T.obj.hom).obj B) // directCompatible a} :=
  Equiv.ofBijective
    (fun k => ⟨classify (k ≫ inc),
      (D.globalRelativeActionLocus_factors_iff C f s P W lam R e T (k ≫ inc)).mp ⟨k, rfl⟩⟩)
    (by
      constructor
      · intro k l h
        apply (cancel_mono inc).mp
        exact (classify).injective (congrArg Subtype.val h)
      · rintro ⟨a, ha⟩
        let g := (classify).symm a
        have hg : directCompatible (classify g) := by
          simpa only [g, Equiv.apply_symm_apply] using ha
        obtain ⟨k, hk⟩ :=
          (D.globalRelativeActionLocus_factors_iff C f s P W lam R e T g).mpr hg
        exact ⟨k, Subtype.ext ((congrArg (classify) hk).trans ((classify).apply_symm_apply a))⟩)

/-- The classification uses canonical restriction of the universal action. -/
theorem globalRelativeActionLocusHomEquiv_apply
    (k : T.obj ⟶ D.globalRelativeActionLocus C f s P W lam R e) :
    (D.globalRelativeActionLocusHomEquiv C f s P W lam R e T k).val =
      (relativeEndRestrict B (k ≫ inc)).comp aU :=
  relativeIntegralActionUniversalHomEquiv_apply B (D.harrisHodgePELIntegralBasis C) R e T
    (k ≫ inc)

/-- The classification commutes with canonical restriction along maps of tests. -/
theorem globalRelativeActionLocusHomEquiv_comp
    {T' : ObjectProperty.FullSubcategory (fun U : Over S => IsLocallyNoetherian U.left)}
    (g : T ⟶ T') (k : T'.obj ⟶ D.globalRelativeActionLocus C f s P W lam R e) :
    (D.globalRelativeActionLocusHomEquiv C f s P W lam R e T (g.hom ≫ k)).val =
      (relativeEndRestrict B g.hom).comp
        (D.globalRelativeActionLocusHomEquiv C f s P W lam R e T' k).val := by
  change classify ((g.hom ≫ k) ≫ inc) = (relativeEndRestrict B g.hom).comp
    (relativeIntegralActionUniversalHomEquiv B (D.harrisHodgePELIntegralBasis C) R e T'
      (k ≫ inc))
  rw [Category.assoc]
  exact relativeIntegralActionLocusHomEquiv_comp B (D.harrisHodgePELIntegralBasis C) R e
    (relativeEndomorphismPower_isLocallyNoetherian R) g (k ≫ inc)

end Relative

end Langlands.Shimura.CentralSimpleUnitaryData
