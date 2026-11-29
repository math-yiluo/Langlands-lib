import Langlands.Global.AdelicRelativeCorootIwasawaMeasure
import Langlands.Global.AdelicNormOneQuotientIso

/-! # Compatibility of the normalizing scalars in nested Iwasawa formulas -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace Langlands.Global.StandardParabolicFamily

section Products

private theorem measurePreserving_smul {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μa : Measure A} {μb : Measure B} {f : A → B} (hf : MeasurePreserving f μa μb) (c : ℝ≥0∞) :
    MeasurePreserving f (c • μa) (c • μb) :=
  ⟨hf.measurable, by rw [Measure.map_smul _ hf.measurable.aemeasurable, hf.map_eq]⟩

private theorem measurePreserving_reorderNested
    {A B C D L U K : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] [MeasurableSpace L] [MeasurableSpace U] [MeasurableSpace K]
    (da : Measure A) (db : Measure B) (dc : Measure C) (dd : Measure D) (dl : Measure L)
    (du : Measure U) (dk : Measure K) [SFinite da] [SFinite db] [SFinite dc] [SFinite dd]
    [SFinite dl] [SFinite du] [SFinite dk] :
    MeasurePreserving
      (fun z : (A × (B × ((C × (D × L)) × U))) × K =>
        (((z.1.1, z.1.2.2.1.1), ((z.1.2.1, z.1.2.2.1.2.1), z.1.2.2.1.2.2)), (z.1.2.2.2, z.2)))
      ((da.prod (db.prod ((dc.prod (dd.prod dl)).prod du))).prod dk)
      (((da.prod dc).prod ((db.prod dd).prod dl)).prod (du.prod dk)) := by
  let dRest := dd.prod dl
  let dInner := dc.prod dRest
  have h1 := ((MeasurePreserving.id da).prod
    ((measurePreserving_prodAssoc db dInner du).symm MeasurableEquiv.prodAssoc)).prod
      (MeasurePreserving.id dk)
  have h2 := ((measurePreserving_prodAssoc da (db.prod dInner) du).symm
    MeasurableEquiv.prodAssoc).prod (MeasurePreserving.id dk)
  have h3 := measurePreserving_prodAssoc (da.prod (db.prod dInner)) du dk
  have hswap₀ : MeasurePreserving Prod.swap (db.prod dc) (dc.prod db) :=
    Measure.measurePreserving_swap
  have hswap := (measurePreserving_prodAssoc dc db dRest).comp
    (hswap₀.prod (MeasurePreserving.id dRest))
  have h4 := ((MeasurePreserving.id da).prod (hswap.comp
    ((measurePreserving_prodAssoc db dc dRest).symm MeasurableEquiv.prodAssoc))).prod
      (MeasurePreserving.id (du.prod dk))
  have h5 := ((measurePreserving_prodAssoc da dc (db.prod dRest)).symm
    MeasurableEquiv.prodAssoc).prod (MeasurePreserving.id (du.prod dk))
  have h6 := ((MeasurePreserving.id (da.prod dc)).prod
    ((measurePreserving_prodAssoc db dd dl).symm MeasurableEquiv.prodAssoc)).prod
      (MeasurePreserving.id (du.prod dk))
  exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))

private theorem measurePreserving_compactProduct {U K : Type*} [MeasurableSpace U]
    [MeasurableSpace K] [Group K] [MeasurableMul₂ K]
    (du : Measure U) [IsProbabilityMeasure du] (dk : Measure K) [SFinite dk]
    [IsMulLeftInvariant dk] {i : U → K} (hi : Measurable i) :
    MeasurePreserving (fun z : U × K => i z.1 * z.2) (du.prod dk) dk := by
  have h := (MeasurePreserving.id du).skew_product (g := fun u k => i u * k)
    ((hi.comp measurable_fst).mul measurable_snd) (Filter.Eventually.of_forall fun u =>
      (measurePreserving_mul_left dk (i u)).map_eq)
  exact measurePreserving_snd.comp h

private theorem eq_scalar_of_measurePreserving_smul {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {dx : Measure X} {dy : Measure Y} {f : X → Y}
    {a b : ℝ≥0∞} (ha : a ≠ 0) (h₁ : MeasurePreserving f (a • dx) dy)
    (h₂ : MeasurePreserving f (b • dx) dy) {S : Set Y} (h0 : dy S ≠ 0) (hfin : dy S ≠ ⊤) : a = b := by
  have h₁' := h₁.map_eq
  have h₂' := h₂.map_eq
  rw [Measure.map_smul _ h₁.measurable.aemeasurable] at h₁'
  rw [Measure.map_smul _ h₂.measurable.aemeasurable] at h₂'
  have hval := congrArg (fun d : Measure Y => d S) h₁'
  rw [Measure.smul_apply, smul_eq_mul] at hval
  have hm0 : Measure.map f dx S ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hval
    exact h0 hval.symm
  have hmfin : Measure.map f dx S ≠ ⊤ := by
    intro hz
    rw [hz, ENNReal.mul_top ha] at hval
    exact hfin hval.symm
  apply (ENNReal.mul_left_inj hm0 hmfin).mp
  simpa only [Measure.smul_apply, smul_eq_mul] using
    congrArg (fun d : Measure Y => d S) (h₁'.trans h₂'.symm)

end Products

open GroupScheme AdelicGroupPoints AdelicSubgroupPoints PositiveRealTorus
  AdelicGroupPoints.ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

private local instance nestedCorootRadicalLocallyCompact (J : StandardIndex F G fam.i fam.ν) :
    LocallyCompactSpace (adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J))) :=
  (isClosed_adelicPoints_range F G (fam.iU J ≫ fam.p J)).locallyCompactSpace

private local instance nestedCorootRadicalSFinite (J : StandardIndex F G fam.i fam.ν) :
    SFinite (normalizedHaarMeasure F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J))) := by
  unfold normalizedHaarMeasure
  infer_instance

variable {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "M" => fam.M Q
local notation "j" => (fam.l Q ≫ fam.p Q)
private local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ
local notation "Kₗ" => K.comap (map F M G j).toMonoidHom

local notation "X[" f "," J "]" => ((f).relativeSimpleRoots J → ℝ)
local notation "N[" f "," J "]" => adelicPoints F _ (SubgroupFunctor.range ((f).iU J ≫ (f).p J))
local notation "Nₒ" => N[fam,Q]
local notation "Nᵢ" => N[fam,I]
local notation "Nₗ" => N[low,L]
local notation "Xₒ" => X[fam,Q]
local notation "Xᵢ" => X[fam,I]
local notation "Xₗ" => X[low,L]
local notation "Mᵢ" => normOneSubgroup F (fam.M I)
local notation "Mₗ" => normOneSubgroup F ((low).M L)
local notation "M₁" => normOneSubgroup F M
local notation "G₁" => normOneSubgroup F G
local notation "e" => fam.intrinsicNestedLeviIso Q I hIQ
local notation "u" => normOnePointsIso e
local notation "q" => normOneQuotientIso e
local notation "dG" => (Measure.haar : Measure G₁)
local notation "dMₒ" => (Measure.haar : Measure M₁)
local notation "dMᵢ" => (Measure.haar : Measure Mᵢ)
local notation "dMₗ" => (Measure.haar : Measure Mₗ)
local notation "dK" => compactHaarProbability F G K hK.isCompact
local notation "dN[" f "," J "]" => normalizedHaarMeasure F _ (SubgroupFunctor.range ((f).iU J ≫ (f).p J))
local notation "dNₒ" => dN[fam,Q]
local notation "dNᵢ" => dN[fam,I]
local notation "dNₗ" => dN[low,L]
local notation "V[" f "," J "]" => ((volume : Measure ((f).relativeSimpleRoots J → ℝ)).withDensity ((f).relativeSplitCoordinateDensity J))
local notation "dXₒ" => V[fam,Q]
local notation "dXᵢ" => V[fam,I]
local notation "dXₗ" => V[low,L]

local notation "Dₗ" => (Nₗ × (Xₗ × Mₗ)) × Kₗ
local notation "D" => (Nₒ × (Xₒ × Dₗ)) × K
local notation "D'" => ((Nₒ × Nₗ) × ((Xₒ × Xₗ) × Mₗ)) × (Kₗ × K)
local notation "addX" => fam.nestedRelativeSplitAdd hIQ

/-- The intrinsic Levi isomorphism takes the chosen group and rational quotient
Haar measures to their ambient counterparts with the same positive scalar. -/
theorem intrinsicNestedLeviIsoHaar :
    ∃ s : ℝ≥0, 0 < s ∧
      MeasurePreserving u dMₗ ((s : ℝ≥0∞) • dMᵢ) ∧
      MeasurePreserving q (normOneRationalQuotientHaarMeasure F ((low).M L))
        ((s : ℝ≥0∞) • normOneRationalQuotientHaarMeasure F (fam.M I)) := by
  let m := Measure.map u dMₗ
  let : m.IsHaarMeasure := (u).isHaarMeasure_map dMₗ
  let : m.Regular := Measure.Regular.map (u).toHomeomorph
  let s := haarScalarFactor m dMᵢ
  have hscalar : m = (s : ℝ≥0∞) • dMᵢ := isMulLeftInvariant_eq_smul_of_regular m dMᵢ
  let hSrc := isDiscrete_rationalNormOneSubgroup F ((low).M L)
  let hDst := isDiscrete_rationalNormOneSubgroup F (fam.M I)
  have hm : MeasurePreserving u dMₗ m := ⟨(u).continuous.measurable, rfl⟩
  have hq := LeftCosetSpace.measurePreserving_discreteQuotientMeasure u
    (rationalNormOneSubgroup F ((low).M L)) (rationalNormOneSubgroup F (fam.M I))
    (normOnePointsIso_rational e) hSrc hDst dMₗ m hm
  refine ⟨s, haarScalarFactor_pos_of_isHaarMeasure _ _, hscalar ▸ hm, ⟨(q).measurable, ?_⟩⟩
  calc
    _ = LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F (fam.M I)) hDst m := hq.map_eq
    _ = _ := by
      rw [hscalar]
      exact LeftCosetSpace.quotientMeasure_smul _ _ _ _

private theorem measurePreserving_nestedWeightedSplit :
    MeasurePreserving addX ((dXₒ).prod dXₗ) dXᵢ := by
  have hf := (fam.nestedSplitHaarCoordinates hIQ).1
  have hw := measurePreserving_withDensity_comp hf (fam.measurable_relativeSplitCoordinateDensity I)
  have he : (fun z : Xₒ × Xₗ => fam.relativeSplitCoordinateDensity Q z.1 *
      (low).relativeSplitCoordinateDensity L z.2) = fam.relativeSplitCoordinateDensity I ∘ addX :=
    funext fun z => (fam.nestedSplitDensity hIQ z.1 z.2).symm
  rw [prod_withDensity (fam.measurable_relativeSplitCoordinateDensity Q)
    ((low).measurable_relativeSplitCoordinateDensity L), he]
  exact hw

private def intrinsicCompactMap (k : Kₗ) : K :=
  ⟨map F M G j k.val, k.property⟩

private theorem continuous_intrinsicCompactMap : Continuous (fam.intrinsicCompactMap (Q := Q) (K := K)) :=
  ((map F M G j).continuous.comp continuous_subtype_val).subtype_mk _

private def combineCoordinates (radical : Nₒ × Nₗ → Nᵢ) (v : D') : (Nᵢ × (Xᵢ × Mᵢ)) × K :=
  ((radical v.1.1, (addX v.1.2.1, u v.1.2.2)), fam.intrinsicCompactMap (Q := Q) v.2.1 * v.2.2)

private def nestedCoordinateOrder (z : D) : D' :=
  (((z.1.1, z.1.2.2.1.1), ((z.1.2.1, z.1.2.2.1.2.1), z.1.2.2.1.2.2)), (z.1.2.2.2, z.2))

private def applyInnerCoordinates (hKₗ : IsIwasawaCompact ((low).p (low).bot) Kₗ)
    (z : D) : (Nₒ × (Xₒ × M₁)) × K :=
  ((z.1.1, (z.1.2.1, (low).relativeCorootGroupCoordinates L hKₗ z.1.2.2)), z.2)

private theorem groupCoordinates_combine (hKₗ : IsIwasawaCompact ((low).p (low).bot) Kₗ)
    (radical : Nₒ × Nₗ → Nᵢ)
    (hRadical : ∀ v, (radical v).val = v.1.val * map F M G j v.2.val) :
    fam.relativeCorootGroupCoordinates I hK ∘ fam.combineCoordinates hIQ radical ∘
        fam.nestedCoordinateOrder (K := K) hIQ =
      fam.relativeCorootGroupCoordinates Q hK ∘ fam.applyInnerCoordinates hIQ hKₗ := by
  funext z
  apply Subtype.ext
  let n := z.1.1
  let x := z.1.2.1
  let v := z.1.2.2
  let k := z.2
  change (fam.relativeCorootGroupCoordinates I hK
      ((radical (n, v.1.1), (addX (x, v.1.2.1), u v.1.2.2)), fam.intrinsicCompactMap (Q := Q) v.2 * k)).val =
    (fam.relativeCorootGroupCoordinates Q hK
      ((n, (x, (low).relativeCorootGroupCoordinates L hKₗ v)), k)).val
  rw [fam.relativeCorootGroupCoordinates_val, fam.relativeCorootGroupCoordinates_val,
    (low).relativeCorootGroupCoordinates_val, hRadical, (fam.nestedSplitHaarCoordinates hIQ).2.2]
  dsimp only [Prod.fst, Prod.snd]
  have hLevi : map F (fam.M I) G (fam.l I ≫ fam.p I) (u v.1.2.2).val =
      map F M G j (map F ((low).M L) M ((low).l L ≫ (low).p L) v.1.2.2.val) := by
    change map F (fam.M I) G (fam.l I ≫ fam.p I)
        (map F ((low).M L) (fam.M I) (e).hom v.1.2.2.val) = _
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, fam.intrinsicNestedLeviIso_hom_comp Q I hIQ]
  have hcomm : Commute (fam.relativeSplitAdelicPoint Q x) (map F M G j v.1.1.val) := by
    unfold relativeSplitAdelicPoint
    exact (positivePointMap_commute F M (fam.A Q) (fam.a Q)
      (fam.isCompatible Q).splitComponent.1.2 ((fam.relativeSplitCoordinatesEquiv Q).symm x).val
      v.1.1.val).map (map F M G j)
  rw [hLevi]
  change (n.val * map F M G j v.1.1.val) *
      ((fam.relativeSplitAdelicPoint Q x * map F M G j ((low).relativeSplitAdelicPoint L v.1.2.1)) *
        map F M G j (map F ((low).M L) M ((low).l L ≫ (low).p L) v.1.2.2.val)) *
        (map F M G j v.2.val * k.val) = _
  simp only [map_mul, ← mul_assoc]
  exact congrArg (fun t => t * map F M G j ((low).relativeSplitAdelicPoint L v.1.2.1) *
      map F M G j (map F ((low).M L) M ((low).l L ≫ (low).p L) v.1.2.2.val) *
      map F M G j v.2.val * k.val) (by
    simpa only [mul_assoc] using congrArg (n.val * ·) hcomm.eq.symm)

/-- The coroot Haar scalar for the ambient inner parabolic is the product of the
outer scalar, the intrinsic scalar, and the Haar scale of the nested Levi isomorphism. -/
def NestedCorootIwasawaMeasureStatement (hKₗ : IsIwasawaCompact ((low).p (low).bot) Kₗ) : Prop :=
  ∀ (cᵢ cₒ cₗ s : ℝ≥0), 0 < cᵢ →
    MeasurePreserving (fam.relativeCorootGroupCoordinates I hK)
      ((cᵢ : ℝ≥0∞) • fam.relativeCorootGroupMeasure I hK) dG →
    MeasurePreserving (fam.relativeCorootGroupCoordinates Q hK)
      ((cₒ : ℝ≥0∞) • fam.relativeCorootGroupMeasure Q hK) dG →
    MeasurePreserving ((low).relativeCorootGroupCoordinates L hKₗ)
      ((cₗ : ℝ≥0∞) • (low).relativeCorootGroupMeasure L hKₗ) dMₒ →
    MeasurePreserving u dMₗ ((s : ℝ≥0∞) • dMᵢ) → cᵢ = cₒ * cₗ * s

set_option maxHeartbeats 4000000 in
theorem nestedCorootIwasawaMeasure (hKₗ : IsIwasawaCompact ((low).p (low).bot) Kₗ) :
    fam.NestedCorootIwasawaMeasureStatement hIQ hK hKₗ := by
  intro cᵢ cₒ cₗ s hcᵢ hI hQ hL hIso
  obtain ⟨rN, hrN, hN⟩ := fam.exists_intrinsicRadicalProduct hIQ
  let innerMeasure := (low).relativeCorootGroupMeasure L hKₗ
  let : SFinite ((low).relativeCorootGroupMeasure L hKₗ) := by
    unfold relativeCorootGroupMeasure
    infer_instance
  let dKₗ := compactHaarProbability F M Kₗ hKₗ.isCompact
  let inputMeasure : Measure D := ((dNₒ).prod ((dXₒ).prod innerMeasure)).prod dK
  let groupedMeasure : Measure D' :=
    (((dNₒ).prod dNₗ).prod (((dXₒ).prod dXₗ).prod dMₗ)).prod ((dKₗ).prod dK)
  have hOrder : MeasurePreserving (fam.nestedCoordinateOrder (K := K) hIQ) inputMeasure groupedMeasure :=
    measurePreserving_reorderNested dNₒ dXₒ dNₗ dXₗ dMₗ dKₗ dK
  have hKprod : MeasurePreserving (fun z : Kₗ × K => fam.intrinsicCompactMap (Q := Q) z.1 * z.2)
      ((dKₗ).prod dK) dK := measurePreserving_compactProduct dKₗ dK
        (fam.continuous_intrinsicCompactMap (Q := Q) (K := K)).measurable
  have hCombined := (hN.prod ((fam.measurePreserving_nestedWeightedSplit hIQ).prod hIso)).prod hKprod
  rw [Measure.prod_smul_right, Measure.prod_smul_right, Measure.prod_smul_left] at hCombined
  have hMerge : MeasurePreserving (fam.combineCoordinates hIQ rN) groupedMeasure
      ((s : ℝ≥0∞) • fam.relativeCorootGroupMeasure I hK) := hCombined
  have hNested := ((MeasurePreserving.id dNₒ).prod ((MeasurePreserving.id dXₒ).prod hL)).prod
    (MeasurePreserving.id dK)
  rw [Measure.prod_smul_right, Measure.prod_smul_right, Measure.prod_smul_left] at hNested
  let a : ℝ≥0∞ := (cₒ : ℝ≥0∞) * (cₗ : ℝ≥0∞)
  have hApply : MeasurePreserving (fam.applyInnerCoordinates hIQ hKₗ) (a • inputMeasure)
      ((cₒ : ℝ≥0∞) • fam.relativeCorootGroupMeasure Q hK) := by
    have hScaled := measurePreserving_smul hNested (cₒ : ℝ≥0∞)
    rw [smul_smul] at hScaled
    exact hScaled
  have hFull := hQ.comp hApply
  rw [← fam.groupCoordinates_combine hIQ hK hKₗ rN hrN] at hFull
  have hFold := measurePreserving_smul (hMerge.comp hOrder) a
  rw [smul_smul] at hFold
  have hSecond : MeasurePreserving (fam.relativeCorootGroupCoordinates I hK)
      ((a * (s : ℝ≥0∞)) • fam.relativeCorootGroupMeasure I hK) dG := by
    refine ⟨hI.measurable, ?_⟩
    rw [← hFold.map_eq, Measure.map_map hI.measurable hFold.measurable]
    exact hFull.map_eq
  obtain ⟨S, hSc, hS⟩ := exists_compact_mem_nhds (1 : G₁)
  have he := eq_scalar_of_measurePreserving_smul (ENNReal.coe_ne_zero.mpr hcᵢ.ne') hI hSecond
    (measure_pos_of_mem_nhds dG hS).ne' (show dG S < ⊤ from hSc.measure_lt_top).ne
  exact ENNReal.coe_injective (by simpa only [ENNReal.coe_mul, a] using he)

end Langlands.Global.StandardParabolicFamily
