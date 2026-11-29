import Langlands.Global.AdelicIntrinsicRadicalHaar
import Langlands.Global.AdelicNestedRadicalHaar
import Langlands.HarmonicAnalysis.TriangularHaarModulus

/-! # The modulus in successive standard Levi coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj NNReal ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global

open GroupScheme AdelicGroupPoints AdelicSubgroupPoints

section ProductModulus

variable {A B C : Type*} [Group A] [Group B] [Group C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
  [LocallyCompactSpace A] [LocallyCompactSpace B] [LocallyCompactSpace C]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [BorelSpace A] [BorelSpace B] [BorelSpace C]

private theorem mulEquivHaarChar_of_product
    (da : Measure A) (db : Measure B) (dg : Measure C) [SFinite db]
    [da.IsHaarMeasure] [da.Regular] [db.IsHaarMeasure] [db.Regular] [dg.IsHaarMeasure] [dg.Regular]
    (a : A ≃ₜ* A) (b : B ≃ₜ* B) (c : C ≃ₜ* C) {f : A × B → C}
    (hf : MeasurePreserving f (da.prod db) dg) (hc : c ∘ f = f ∘ Prod.map a b) :
    mulEquivHaarChar c = mulEquivHaarChar a * mulEquivHaarChar b := by
  apply HarmonicAnalysis.mulEquivHaarChar_eq_of_smul_map dg c
  let r := mulEquivHaarChar a
  let s := mulEquivHaarChar b
  have ha : Measurable a := a.continuous.measurable
  have hb : Measurable b := b.continuous.measurable
  have hcmeas : Measurable c := c.continuous.measurable
  calc
    (r * s) • dg.map c =
        Measure.map f ((r • da.map a).prod (s • db.map b)) := by
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        Measure.map_smul _ hf.measurable.aemeasurable, Measure.map_prod_map _ _ ha hb,
        Measure.map_map hf.measurable (ha.prodMap hb),
        ← hc, ← Measure.map_map hcmeas hf.measurable, hf.map_eq]
    _ = dg := by
      rw [mulEquivHaarChar_smul_map, mulEquivHaarChar_smul_map, hf.map_eq]

end ProductModulus

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "rad(" J ")" => SubgroupFunctor.range (fam.iU J ≫ fam.p J)
local notation "N(" J ")" => adelicPoints F G rad(J)

local instance radicalClosed (J : Idx) : IsClosed (N(J) : Set (AdelicGroupPoints F G)) :=
  isClosed_adelicPoints_range F G (fam.iU J ≫ fam.p J)

local instance radicalLocallyCompact (J : Idx) : LocallyCompactSpace N(J) :=
  (radicalClosed fam J).locallyCompactSpace

private theorem exists_radicalConjugation (J : Idx) (p : AdelicGroupPoints F (fam.P J)) :
    ∃ c : N(J) ≃ₜ* N(J),
      (∀ n : N(J), (c n).val = map F (fam.P J) G (fam.p J) p * n.val *
        (map F (fam.P J) G (fam.p J) p)⁻¹) ∧
      mulEquivHaarChar c = (characterNorm F (fam.P J)
        (Lie.adjointDeterminantCharacter (fam.P J)).toMul p : ℝ≥0) := by
  obtain ⟨⟨ζ, hζ⟩, hcompare⟩ := standardCocharacter F G fam.connectedReductive fam.T fam.i
    fam.maximalSplit fam.ν fam.generic J.val J.property
  let χ := CommGroupScheme.groupHom ζ ≫ fam.i
  have hP : (Dynamic.parabolic χ).IsRepresentedBy (fam.p J) := by
    rw [← (hcompare ζ hζ).1, ← (fam.isCompatible J).parabolic_eq]
    exact (fam.isCompatible J).parabolic.isClosedSubgroup.isRepresentedBy_range
  have hN : (Dynamic.unipotent χ).IsRepresentedBy (fam.iU J ≫ fam.p J) := by
    rw [← (hcompare ζ hζ).2.2, ← fam.range_radical_eq_standardUnipotent J]
    exact IsClosedSubgroup.isRepresentedBy_range (fam.closedU J)
  let g : Subgroup.normalizer (N(J) : Set (AdelicGroupPoints F G)) :=
    ⟨map F (fam.P J) G (fam.p J) p, map_parabolic_mem_normalizer F hP hN p⟩
  let c := HaarModulus.normalizerConj _ g
  refine ⟨c, fun _ => rfl, ?_⟩
  have hc : mulEquivHaarChar c = (parabolicModulus F hP hN p : ℝ≥0) := by
    rw [parabolicModulus_apply]
    exact Aubert.General.CorrectedFiltration.mulEquivHaarChar_eq_closedNormalizerCharacter
      _ (isClosed_range_map_unipotent F hN) g (ContinuousMulEquiv.refl N(J)) c (fun _ => rfl)
  rw [hc]
  exact IwasawaCompatibleMeasure.parabolicModulus_eq_characterNorm
    adelicParabolicModulus fam.connectedReductive hP hN p

private theorem regular_normalizedRadicalHaar (J : Idx) :
    (normalizedHaarMeasure F G rad(J)).Regular := by
  unfold normalizedHaarMeasure
  exact Measure.Regular.smul (quotientMassNormalizer_ne_top F G rad(J))

private theorem isHaarMeasure_normalizedRadicalHaar (J : Idx) :
    (normalizedHaarMeasure F G rad(J)).IsHaarMeasure := by
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G rad(J)) :=
    fam.compactSpace_radicalRationalQuotient J
  exact isHaarMeasure_normalizedHaarMeasure rad(J)

variable {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)

local notation "j" => (fam.l Q ≫ fam.p Q)
local notation "M" => fam.M Q
local instance outerLeviAffineHom : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ
set_option quotPrecheck false in
local notation "r" => SubgroupFunctor.range ((low).iU L ≫ (low).p L)
local notation "Nₗ" => adelicPoints F M r
local notation "da" => normalizedHaarMeasure F G rad(Q)
local notation "db" => normalizedHaarMeasure F M r
local notation "dg" => normalizedHaarMeasure F G rad(I)

set_option maxHeartbeats 3500000 in
/-- Normalized Haar in the outer radical and the intrinsic radical pushes forward by
their multiplication to the normalized Haar of the ambient inner radical. -/
theorem exists_intrinsicRadicalProduct :
    ∃ f : N(Q) × Nₗ → N(I),
      (∀ a, (f a).val = a.1.val * map F M G j a.2.val) ∧
      MeasurePreserving f ((da).prod db) dg := by
  let g := low
  let J := L
  obtain ⟨d⟩ := fam.nestedRadicalSplit I Q hIQ
  obtain ⟨c⟩ := fam.nestedRadicalCoordinates d
  obtain ⟨e, he, _, heMeasure⟩ := fam.intrinsicRadicalHaar d hIQ
  let f := fun a : N(Q) × Nₗ => c.normal a.1 * c.sectionHom (e a.2)
  have hf (a : N(Q) × Nₗ) : (f a).val = a.1.val * map F M G j a.2.val := by
    change (c.normal a.1).val * (c.sectionHom (e a.2)).val = _
    rw [c.normal_coe, c.section_coe, he]
  let : LocallyCompactSpace Nₗ := radicalLocallyCompact g J
  let : (da).IsHaarMeasure := fam.isHaarMeasure_normalizedRadicalHaar Q
  let : (db).IsHaarMeasure := g.isHaarMeasure_normalizedRadicalHaar J
  have hRad := fam.nestedRadicalHaar d c
  have hProduct := (MeasurePreserving.id da).prod heMeasure
  have hMap := hRad.comp hProduct
  exact ⟨f, hf, hMap⟩

/-- At compatible points of two nested parabolics and the intrinsic parabolic in
the outer Levi, the ambient half-modulus is the product of the two half-moduli. -/
def NestedIntrinsicHalfModulusStatement : Prop :=
  ∀ (x : AdelicGroupPoints F (fam.P I)) (y : AdelicGroupPoints F (fam.P Q))
    (z : AdelicGroupPoints F ((low).P L)),
    map F (fam.P I) G (fam.p I) x = map F (fam.P Q) G (fam.p Q) y →
    map F (fam.P I) G (fam.p I) x = map F M G j (map F ((low).P L) M ((low).p L) z) →
    fam.halfModulus I x = fam.halfModulus Q y * (low).halfModulus L z

set_option maxHeartbeats 1500000 in
theorem nestedIntrinsicHalfModulus : fam.NestedIntrinsicHalfModulusStatement hIQ := by
  intro x y z hxy hxz
  let g := low
  let J := L
  let : LocallyCompactSpace Nₗ := radicalLocallyCompact g J
  obtain ⟨f, hf, hMap⟩ := fam.exists_intrinsicRadicalProduct hIQ
  let : (da).IsHaarMeasure := fam.isHaarMeasure_normalizedRadicalHaar Q
  let : (db).IsHaarMeasure := g.isHaarMeasure_normalizedRadicalHaar J
  let : (dg).IsHaarMeasure := fam.isHaarMeasure_normalizedRadicalHaar I
  let : (da).Regular := fam.regular_normalizedRadicalHaar Q
  let : (db).Regular := g.regular_normalizedRadicalHaar J
  let : (dg).Regular := fam.regular_normalizedRadicalHaar I
  obtain ⟨A, hA, hAchar⟩ := fam.exists_radicalConjugation Q y
  obtain ⟨B, hB, hBchar⟩ := (low).exists_radicalConjugation L z
  obtain ⟨C, hC, hCchar⟩ := fam.exists_radicalConjugation I x
  have hcomp : C ∘ f = f ∘ Prod.map A B := by
    funext a
    apply Subtype.ext
    change (C (f a)).val = (f (A a.1, B a.2)).val
    rw [hC, hf, hf, hA, hB, map_mul, map_mul, map_inv, ← hxy, ← hxz]
    group
  have hchar := mulEquivHaarChar_of_product da db dg A B C hMap hcomp
  rw [hCchar, hAchar, hBchar] at hchar
  rw [fam.halfModulus_eq_sqrt I x, fam.halfModulus_eq_sqrt Q y, (low).halfModulus_eq_sqrt L z,
    hchar, NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul]

end StandardParabolicFamily
end Langlands.Global
