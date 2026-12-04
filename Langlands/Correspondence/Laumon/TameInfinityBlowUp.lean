import Langlands.Correspondence.Laumon.TameInfinityGenericComparison
import Langlands.Correspondence.Laumon.IsolatedNearbyCyclesSummandReduction
import Langlands.Correspondence.Laumon.LocalFourier
import Langlands.Correspondence.Laumon.StrictChartFibreSquares
import WeilConjectures.Compactification.NagataCompactification

/-!
# Geometry of the blow-up chart for the tame Fourier kernel

The map `(t,t') ↦ (tt',t')` is over the target trait. Its arithmetic generic fibre scales the
source coordinate by a unit. The map is compactifiable, and its map on the strict generic
fibres is proper by base change.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

private abbrev scale {S : Scheme.{u}} (a : Γ(S, ⊤)) : AffineSpace PUnit S ⟶ AffineSpace PUnit S :=
  AffineSpace.homOfVector (AffineSpace PUnit S ↘ S) (fun i ↦
    AffineSpace.coord S i * (AffineSpace PUnit S ↘ S).appTop a)

private theorem scale_over {S : Scheme.{u}} (a : Γ(S, ⊤)) :
    scale a ≫ AffineSpace PUnit S ↘ S = AffineSpace PUnit S ↘ S :=
  AffineSpace.homOfVector_over _ _

private theorem scale_comp {S : Scheme.{u}} (a b : Γ(S, ⊤)) :
    scale a ≫ scale b = scale (a * b) := by
  apply AffineSpace.hom_ext
  · simp only [Category.assoc, scale_over]
  · intro i
    let p : AffineSpace PUnit S ⟶ S := AffineSpace PUnit S ↘ S
    have hb : (scale a).appTop (p.appTop b) = p.appTop b := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, scale_over]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change (scale a).appTop ((AffineSpace.homOfVector p _).appTop (AffineSpace.coord S i)) = _
    rw [AffineSpace.homOfVector_appTop_coord, map_mul, hb]
    simp only [scale, AffineSpace.homOfVector_appTop_coord, map_mul, mul_assoc, p]

private theorem scale_one (S : Scheme.{u}) : scale (1 : Γ(S, ⊤)) = 𝟙 _ := by
  apply AffineSpace.hom_ext
  · rw [scale_over, Category.id_comp]
  · intro i
    simp only [scale, AffineSpace.homOfVector_appTop_coord, map_one, mul_one,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]

private theorem isIso_scale {S : Scheme.{u}} {a : Γ(S, ⊤)} (ha : IsUnit a) : IsIso (scale a) := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨⟨scale ↑u⁻¹, by rw [scale_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one, scale_one],
    by rw [scale_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one, scale_one]⟩⟩

section TraitModel

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X Z : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The special fibre inclusion of the nearby-cycles model of a strict chart is the first
projection of the special fibre, after composing with any map out of the chart. -/
theorem traitNearbyModel_i_comp (g : strictChart ι f ⟶ Z) :
    (traitNearbyModel ι f).i ≫ g =
      pullback.fst (strictChartStructure ι f) (strictTraitSpecialPoint k) ≫ g :=
  rfl

end TraitModel

variable (k : Type u) [Field k]

local notation "rS" => endTrait k FourierEnd.dualInfinity
local notation "η" => puncturedEnd k FourierEnd.dualInfinity
local notation "jη" => puncturedEndToTrait k FourierEnd.dualInfinity
local notation "h" => tameInfinityBlowUpMap k
local notation "hη" => tameInfinityBlowUpGenericMap k
local notation "p" => tameInfinityProjection k
local notation "pη" => tameInfinityGenericChart k ↘ η
local notation "a" => tameInfinityGenericToChart k
local notation "rι" => endStrictRingHom k
local notation "π" => strictChartProjection rι p

/-- The target uniformizer viewed as a global section of the arithmetic trait. -/
abbrev tameInfinityUniformizerSection : Γ(rS, ⊤) :=
  (Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k .dualInfinity)

local notation "s" => tameInfinityUniformizerSection k

/-- The blow-up chart map preserves the projection to the trait. -/
theorem tameInfinityBlowUpMap_over : h ≫ p = p := scale_over s

/-- The arithmetic generic map preserves the projection to the generic point. -/
theorem tameInfinityBlowUpGenericMap_over : hη ≫ pη = pη :=
  scale_over ((jη).appTop s)

/-- The generic value of the target uniformizer under the global sections comparison. -/
theorem tameInfinityUniformizerSection_pullback :
    (jη).appTop s =
      (Scheme.ΓSpecIso (.of (endField k))).inv
        ((endUniformizer k .dualInfinity : endRing k) : endField k) := by
  let j := CommRingCat.ofHom (endRing k).subtype
  let e := endUniformizer k .dualInfinity
  change (Spec.map j).appTop ((Scheme.ΓSpecIso (.of (endRing k))).inv e) = _
  have hn := congrArg (fun f : CommRingCat.of (endRing k) ⟶ Γ(η, ⊤) ↦ f e)
    (Scheme.ΓSpecIso_inv_naturality j)
  exact hn.symm

/-- The target uniformizer is invertible on the arithmetic generic point. -/
theorem isUnit_tameInfinityUniformizerSection_on_generic : IsUnit ((jη).appTop s) := by
  rw [tameInfinityUniformizerSection_pullback]
  exact (IsUnit.mk0 _ (endUniformizer_coe_ne_zero k .dualInfinity)).map
    (Scheme.ΓSpecIso (.of (endField k))).inv.hom

/-- The blow-up chart map is an isomorphism on the arithmetic generic fibre. -/
instance isIso_tameInfinityBlowUpGenericMap : IsIso hη :=
  isIso_scale (isUnit_tameInfinityUniformizerSection_on_generic k)

/-- The map of affine charts over the end trait has a compactification. -/
def tameInfinityBlowUpCompactification : Compactification h := by
  letI : (h).IsOver rS := ⟨tameInfinityBlowUpMap_over k⟩
  letI : HasCompactification h := HasCompactification.of_isOver (S := rS) h
  exact HasCompactification.compactification h

private abbrev strictGenericFieldToEta : Spec (.of (endUnramifiedField k)) ⟶ η :=
  Spec.map (CommRingCat.ofHom (endUnramifiedInclusion k))

private theorem strictGenericFieldToEta_comp :
    strictGenericFieldToEta k ≫ jη =
      strictTraitGenericPoint k ≫ Spec.map (CommRingCat.ofHom rι) := by
  rw [strictGenericFieldToEta, puncturedEndToTrait, strictTraitGenericPoint, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1

private abbrev strictGenericToChart : strictChartGeneric rι p ⟶ tameInfinityChart k :=
  pullback.fst (strictChartStructure rι p) (strictTraitGenericPoint k) ≫ strictChartProjection rι p

private theorem strictGenericToChart_isPullback :
    IsPullback (strictGenericToChart k) (strictChartGenericPoint rι p) p
      (strictGenericFieldToEta k ≫ jη) := by
  rw [strictGenericFieldToEta_comp]
  exact (IsPullback.of_hasPullback (strictChartStructure rι p)
    (strictTraitGenericPoint k)).paste_horiz
    (IsPullback.of_hasPullback p (Spec.map (CommRingCat.ofHom rι)))

private def strictGenericToArithmeticGeneric :
    strictChartGeneric rι p ⟶ tameInfinityGenericChart k :=
  (tameInfinityGenericChart_isPullback k).lift (strictGenericToChart k)
    (strictChartGenericPoint rι p ≫ strictGenericFieldToEta k)
    ((strictGenericToChart_isPullback k).w.trans (Category.assoc _ _ _).symm)

private theorem strictGenericToArithmeticGeneric_comp_chart :
    strictGenericToArithmeticGeneric k ≫ a = strictGenericToChart k :=
  IsPullback.lift_fst (tameInfinityGenericChart_isPullback k) _ _ _

private theorem strictGenericToArithmeticGeneric_comp_eta :
    strictGenericToArithmeticGeneric k ≫ pη =
      strictChartGenericPoint rι p ≫ strictGenericFieldToEta k :=
  IsPullback.lift_snd (tameInfinityGenericChart_isPullback k) _ _ _

private theorem strictGenericToArithmeticGeneric_isPullback :
    IsPullback (strictGenericToArithmeticGeneric k) (strictChartGenericPoint rι p) pη
      (strictGenericFieldToEta k) := by
  have outer : IsPullback (strictGenericToArithmeticGeneric k ≫ a)
      (strictChartGenericPoint rι p) p (strictGenericFieldToEta k ≫ jη) := by
    rw [strictGenericToArithmeticGeneric_comp_chart]
    exact strictGenericToChart_isPullback k
  exact IsPullback.of_right outer (strictGenericToArithmeticGeneric_comp_eta k)
    (tameInfinityGenericChart_isPullback k)

local notation "hs" => strictChartGenericMap rι h (tameInfinityBlowUpMap_over k)

private theorem strictGenericToChart_comm :
    hs ≫ strictGenericToChart k = strictGenericToChart k ≫ h := by
  simp only [strictGenericToChart, strictChartGenericMap, pullback.lift_fst_assoc, Category.assoc]
  rw [strictChartMap_projection rι h (tameInfinityBlowUpMap_over k)]

private theorem strictGenericToArithmeticGeneric_comm :
    hs ≫ strictGenericToArithmeticGeneric k = strictGenericToArithmeticGeneric k ≫ hη := by
  refine (tameInfinityGenericChart_isPullback k).hom_ext ?_ ?_
  · have hc : hη ≫ a = a ≫ h := tameInfinityBlowUpGenericMap_comp k
    calc (hs ≫ strictGenericToArithmeticGeneric k) ≫ a
        = hs ≫ strictGenericToChart k := by
          rw [Category.assoc, strictGenericToArithmeticGeneric_comp_chart]
      _ = strictGenericToChart k ≫ h := strictGenericToChart_comm k
      _ = (strictGenericToArithmeticGeneric k ≫ a) ≫ h := by
          rw [strictGenericToArithmeticGeneric_comp_chart]
      _ = (strictGenericToArithmeticGeneric k ≫ hη) ≫ a := by
          rw [Category.assoc, Category.assoc, hc]
  · rw [Category.assoc, strictGenericToArithmeticGeneric_comp_eta, ← Category.assoc,
      strictChartGenericMap_point, Category.assoc, tameInfinityBlowUpGenericMap_over,
      strictGenericToArithmeticGeneric_comp_eta]

private theorem isPullback_strictGenericToArithmeticGeneric :
    IsPullback (strictGenericToArithmeticGeneric k) hs hη (strictGenericToArithmeticGeneric k) := by
  have sq := (strictGenericToArithmeticGeneric_isPullback k).flip
  have outer : IsPullback (hs ≫ strictChartGenericPoint rι p) (strictGenericToArithmeticGeneric k)
      (strictGenericFieldToEta k) (hη ≫ pη) := by
    rw [strictChartGenericMap_point, tameInfinityBlowUpGenericMap_over]
    exact sq
  exact (IsPullback.of_right outer (strictGenericToArithmeticGeneric_comm k) sq).flip

/-- The strict generic map is a base change of the arithmetic generic isomorphism, and is
therefore proper. -/
theorem isProper_tameInfinityBlowUpStrictGenericMap :
    IsProper hs :=
  MorphismProperty.of_isPullback (P := @IsProper) (isPullback_strictGenericToArithmeticGeneric k)
    inferInstance

local notation "G" => tameInfinityGenericNearbyModel k

private abbrev geometricGenericToUnramified : Spec (.of (endGenericClosure k)) ⟶
    Spec (.of (endUnramifiedField k)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))

private abbrev geometricGenericToStrictGeneric : (G).generic ⟶ strictChartGeneric rι p :=
  pullback.fst (strictChartGenericPoint rι p) (geometricGenericToUnramified k)

private abbrev geometricGenericToField : (G).generic ⟶ Spec (.of (endGenericClosure k)) :=
  pullback.snd (strictChartGenericPoint rι p) (geometricGenericToUnramified k)

private abbrev geometricGenericToEta : Spec (.of (endGenericClosure k)) ⟶ η :=
  Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k)))

private theorem geometricGenericToUnramified_comp :
    geometricGenericToUnramified k ≫ strictGenericFieldToEta k = geometricGenericToEta k := by
  rw [geometricGenericToUnramified, strictGenericFieldToEta, geometricGenericToEta,
    ← Spec.map_comp]
  congr 1

private theorem geometricGenericToArithmeticGeneric_isPullback :
    IsPullback (geometricGenericToStrictGeneric k ≫ strictGenericToArithmeticGeneric k)
      (geometricGenericToField k) pη (geometricGenericToEta k) := by
  rw [← geometricGenericToUnramified_comp]
  exact (IsPullback.of_hasPullback (strictChartGenericPoint rι p)
    (geometricGenericToUnramified k)).paste_horiz (strictGenericToArithmeticGeneric_isPullback k)

private theorem genericNearbyModel_input_eq :
    (G).ε = geometricGenericToStrictGeneric k ≫ strictGenericToArithmeticGeneric k := by
  refine (tameInfinityGenericChart_isPullback k).hom_ext ?_ ?_
  · rw [tameInfinityGenericToChart_comp, Category.assoc,
      strictGenericToArithmeticGeneric_comp_chart]
    exact Category.assoc _ _ _
  · have he : (G).ε ≫ pη = geometricGenericToField k ≫ geometricGenericToEta k :=
      IsPullback.lift_snd (tameInfinityGenericChart_isPullback k) _ _ _
    rw [he]
    exact (geometricGenericToArithmeticGeneric_isPullback k).w.symm

/-- The geometric generic fibre is weakly étale over the arithmetic generic chart. -/
theorem weaklyEtale_tameInfinityGenericNearbyModel_input : WeaklyEtale (G).ε := by
  have : Algebra.IndEtale (endField k) (endGenericClosure k) :=
    Algebra.IndEtale.of_isSeparable _ _
  have hβ : WeaklyEtale (geometricGenericToEta k) := inferInstanceAs
    (WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k)))))
  rw [genericNearbyModel_input_eq]
  exact MorphismProperty.of_isPullback (P := @WeaklyEtale)
    (geometricGenericToArithmeticGeneric_isPullback k).flip hβ

/-- The geometric generic square of the blow-up map over the arithmetic generic chart
is Cartesian. -/
theorem isPullback_tameInfinityBlowUpGeometricGenericMap :
    IsPullback (G).ε (traitNearbyGenericMap rι h (tameInfinityBlowUpMap_over k)) hη (G).ε := by
  rw [genericNearbyModel_input_eq]
  exact ((isPullback_traitNearbyGenericMap_fst rι h (tameInfinityBlowUpMap_over k)).flip.paste_vert
    (isPullback_strictGenericToArithmeticGeneric k).flip).flip

local notation "x" => tameInfinityStrictPoint k
local notation "iS" => pullback.fst (strictChartStructure rι p) (strictTraitSpecialPoint k)
local notation "q" => strictChartSpecialStructure rι p
local notation "Hs" => strictChartSpecialMap rι h (tameInfinityBlowUpMap_over k)
local notation "Hc" => strictChartMap rι h (tameInfinityBlowUpMap_over k)

/-- The chosen origin is a section of the special-fibre projection. -/
theorem tameInfinityStrictPoint_comp_structure : x ≫ q = 𝟙 _ := pullback.lift_snd _ _ _

private abbrev originOnChart : Spec (.of k) ⟶ tameInfinityChart k :=
  AffineSpace.homOfVector (endClosedPoint k) fun _ ↦ 0

/-- The strict origin projects to the arithmetic origin after the residue-field map. -/
theorem tameInfinityStrictPoint_comp_chart :
    x ≫ iS ≫ π =
      Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ originOnChart k := by
  rw [← Category.assoc]
  change (rationalStrictChartPoint (originOnChart k) (AffineSpace.homOfVector_over _ _) ≫
    pullback.fst (strictChartStructure rι p) (strictTraitSpecialPoint k)) ≫ π = _
  simp only [rationalStrictChartPoint, strictChartProjection, pullback.lift_fst]

/-- The strict special chart is the base change of the arithmetic chart to the strict residue
point. -/
theorem isPullback_tameInfinitySpecialChart :
    IsPullback (iS ≫ π) q p (strictTraitSpecialPoint k ≫ Spec.map (CommRingCat.ofHom rι)) :=
  (IsPullback.of_hasPullback (strictChartStructure rι p) (strictTraitSpecialPoint k)).paste_horiz
    (IsPullback.of_hasPullback p (Spec.map (CommRingCat.ofHom rι)))

private theorem originOnChart_comp_blowUpMap : originOnChart k ≫ h = originOnChart k := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, tameInfinityBlowUpMap_over]
  · intro j
    change (originOnChart k ≫ scale s).appTop _ = _
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, scale, originOnChart,
      AffineSpace.homOfVector_appTop_coord, map_mul, zero_mul]

/-- The map of special fibres sends the source origin to the target origin. -/
theorem tameInfinityStrictPoint_comp_specialMap : x ≫ Hs = x := by
  have hi : Hs ≫ iS = iS ≫ Hc := pullback.lift_fst _ _ _
  have hh : Hs ≫ (iS ≫ π) = (iS ≫ π) ≫ h := calc
    _ = iS ≫ (Hc ≫ π) := by simp only [← Category.assoc, hi]
    _ = _ := by rw [Category.assoc, strictChartMap_projection]
  refine (isPullback_tameInfinitySpecialChart k).hom_ext ?_ ?_
  · simp only [Category.assoc, hh, reassoc_of% (tameInfinityStrictPoint_comp_chart k),
      tameInfinityStrictPoint_comp_chart, originOnChart_comp_blowUpMap]
  · rw [Category.assoc, strictChartSpecialMap_point]

/-- The strict origin is a closed point because its section is a closed immersion. -/
theorem isClosed_tameInfinityStrictPoint :
    let := strictResidueField k
    IsClosed ({x (IsLocalRing.closedPoint (strictResidueRing k))} :
      Set (strictChartSpecial rι p)) := by
  intro _
  have hclosed : IsClosedImmersion x :=
    isClosedImmersion_of_comp_eq_id q x (tameInfinityStrictPoint_comp_structure k)
  have hr : Set.range (x).base = {x (IsLocalRing.closedPoint (strictResidueRing k))} :=
    Set.range_eq_singleton (fun y ↦ congrArg (x).base (Subsingleton.elim y _))
  have hc : IsClosed (Set.range (x).base) := (x).isClosedEmbedding.isClosed_range
  exact hr ▸ hc

end Langlands.Henniart.Laumon
