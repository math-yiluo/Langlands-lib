import Langlands.Global.AdelicBlockCompactAveragePairing
import Langlands.Global.AdelicLeviPairingContinuity
import Langlands.Global.AdelicParabolicQuotientSplitIntegral

/-! # Compact Iwasawa pairings of block constant terms -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Topology
open scoped CategoryTheory.MonObj ComplexConjugate NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Automorphic.GroupSchemeFunctions
  AdelicGroupPoints GeneralLinearGroupPoints GeneralLinearStandardFamily
  AdelicBlockParabolic AdelicBlockScalarSections AdelicBlockEisensteinGeometry
  StandardParabolicFamily PositiveRealTorus EisensteinConstantTerm
  PrimitiveAdelicHeight RepresentationGrowth
open Langlands.GeneralLinear (BlockShape)

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)

local notation "G" => groupScheme (Fin n) (CommRingCat.of F)
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F n
local notation "J" => blockIndex F n B
local notation "M" => StandardParabolicFamily.M fam J
local notation "e" => blockLeviAdelicEquiv F B
set_option quotPrecheck false in
local notation "leviMap" => AdelicGroupPoints.map F M G ((fam).l J ≫ (fam).p J)
set_option quotPrecheck false in
local notation "N" => AdelicSubgroupPoints.adelicPoints F G
  (SubgroupFunctor.range ((fam).iU J ≫ (fam).p J))
local notation "H" => compactIntersection B F
local notation "K" => standardCompactPoints F n
local notation "M₁" => normOneSubgroup F M
local notation "Γ" => rationalNormOneSubgroup F M
local notation "Q" => NormOneRationalQuotient F M
local notation "dQ" => normOneRationalQuotientHaarMeasure F M
local notation "CF" => Langlands.Automorphic.GroupSchemeFunctions.ContinuousRationalFunctions F G
set_option quotPrecheck false in
local notation "parabolicMap" => (fam).p J
local notation "ΓP" => parabolicRationalNormOneSubgroup parabolicMap
local notation "QP" => LeftCosetSpace ΓP
local notation "dP" => LeftCosetSpace.haarQuotientMeasure ΓP
  (isDiscrete_parabolicRationalNormOneSubgroup parabolicMap)
set_option quotPrecheck false in
local notation "X" => (fam).relativeSimpleRoots J → ℝ
set_option quotPrecheck false in
local notation "bₓ" => ((fam).relativeSplitCoordinatesEquiv J).symm
set_option quotPrecheck false in
local notation "Arel" => relativePositiveSubgroup ((fam).l J ≫ (fam).p J) ((fam).a J)

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) _
private local instance : LocallyOfFiniteType (G).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

private local instance : SecondCountableTopology K :=
  TopologicalSpace.Subtype.secondCountableTopology (K : Set A)

private local instance : BorelSpace K := inferInstanceAs (BorelSpace (K : Set A))

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU

local notation "dK" =>
  compactHaarProbability F G K (And.left (standardCompactPoints_isMaximalCompact F n))
set_option quotPrecheck false in
local notation "ct[" φ "]" => (fam).constantTerm J (evaluate F G φ)

private theorem compactIntersection_factor (h : H) :
    ∃ u : N, (compactIntersectionPoints F B h).val =
      u.val * leviMap (compactIntersectionNormOneLevi F B h).val := by
  let x := B.unipotentPart (Adeles F) h.val
  let u := (adelicHomeomorph F n).symm x.val.val
  have hu : u ∈ N := by
    apply (mem_adelicPoints_unipotent_blockIndex_iff B u).mpr
    change adelicHomeomorph F n ((adelicHomeomorph F n).symm x.val.val) ∈ _
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact ⟨x.val, x.property, rfl⟩
  refine ⟨⟨u, hu⟩, (adelicHomeomorph F n).injective ?_⟩
  rw [map_mul, ← leviEmbedding_leviPointsHom]
  change adelicHomeomorph F n ((adelicHomeomorph F n).symm h.val.val) =
    adelicHomeomorph F n ((adelicHomeomorph F n).symm x.val.val) *
      B.leviEmbedding (Adeles F)
        (blockLeviAdelicEquiv F B ((blockLeviAdelicEquiv F B).symm
          (B.leviProjection (Adeles F) h.val)))
  rw [ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply]
  exact (congrArg Subtype.val ((B.decomposition (Adeles F)).left_inv h.val)).symm

private theorem compactIntersection_covariance
    (f : AdelicGroupPoints F G → ℂ) (hU : ∀ (u : N) g, f (u.val * g) = f g)
    (b : Arel) (m : normOneSubgroup F M) (h : H) (k : standardCompactPoints F n) :
    f (leviMap m.val * ((fam).relativeSplitPoint J b *
      (compactIntersectionPoints F B h * k).val)) =
    f (leviMap (m * compactIntersectionNormOneLevi F B h).val *
      ((fam).relativeSplitPoint J b * k.val)) := by
  obtain ⟨u, hu⟩ := compactIntersection_factor F B h
  let a := (fam).relativeSplitPoint J b
  let ell := (compactIntersectionNormOneLevi F B h).val
  let y := leviMap m.val * a
  let p := (fam).p J
  let yP := AdelicGroupPoints.map F M ((fam).P J) ((fam).l J) m.val *
    (fam).relativeParabolicSplitPoint J b
  have hy : AdelicGroupPoints.map F ((fam).P J) G p yP = y := by
    simp only [p, yP, y, a, map_mul, relativeParabolicSplitPoint, relativeSplitPoint,
      map_comp_apply_of_hom]
  have hConj : y * u.val * y⁻¹ ∈ N := by
    rw [← hy]
    exact conj_mem_adelicPoints_range p ((fam).iU J)
      ((fam).isUnipotentRadical J).1.isNormal yP u.property
  have hCommute : Commute a (leviMap ell) := by
    dsimp only [a, relativeSplitPoint]
    exact (positivePointMap_commute F M ((fam).A J) ((fam).a J)
      ((fam).isCompatible J).splitComponent.1.2 b.val ell).map leviMap
  rw [Subgroup.coe_mul, hu, Subgroup.coe_mul, map_mul]
  change f (leviMap m.val * (a * (u.val * leviMap ell * k.val))) =
    f ((leviMap m.val * leviMap ell) * (a * k.val))
  calc
    _ = f ((y * u.val * y⁻¹) * (leviMap m.val * (a * (leviMap ell * k.val)))) := by
      congr 1
      dsimp only [y]
      group
    _ = f (leviMap m.val * (a * (leviMap ell * k.val))) :=
      hU ⟨_, hConj⟩ _
    _ = _ := by rw [← mul_assoc a, hCommute.eq, mul_assoc (leviMap ell), ← mul_assoc]

private abbrev compactConstantTermSlice (φ : CF)
    (b : Arel) (k : K) (m : AdelicGroupPoints F M) : ℂ :=
  (fam).constantTerm J (evaluate F G φ) (leviMap m * ((fam).relativeSplitPoint J b * k.val))

private theorem compactConstantTermSlice_invariant (φ : CF)
    (b : Arel) (k : K) :
    IsLeftInvariantUnder F M (rationalSubgroup F M) (compactConstantTermSlice F B φ b k) := by
  rintro _ ⟨r, rfl⟩ m
  dsimp only [compactConstantTermSlice]
  rw [map_mul, mul_assoc, (fam).constantTerm_leviRational_mul J φ]

private theorem compactConstantTermSlice_covariance (φ : CF)
    (hU : ∀ (u : N) g, (fam).constantTerm J (evaluate F G φ) (u.val * g) =
      (fam).constantTerm J (evaluate F G φ) g)
    (b : Arel) (h : H) (k : K) (q : Q) :
    normOneRationalRestriction (compactConstantTermSlice F B φ b
      (compactIntersectionPoints F B h * k)) q =
      normOneRationalRestriction (compactConstantTermSlice F B φ b k)
        (LeftCosetSpace.rightTranslate Γ (compactIntersectionNormOneLevi F B h) q) := by
  obtain ⟨m, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
  rw [LeftCosetSpace.rightTranslate_mk,
    normOneRationalRestriction_mk (compactConstantTermSlice_invariant F B φ b _),
    normOneRationalRestriction_mk (compactConstantTermSlice_invariant F B φ b _)]
  exact compactIntersection_covariance F B _ hU b m h k

private theorem continuous_compactPointsMatrix : Continuous (compactPointsMatrix F (n := n)) :=
  ((adelicHomeomorph F n).continuous.comp continuous_subtype_val).subtype_mk _

private theorem integral_compactConstantTermSlice
    (hK : IsIwasawaCompact ((fam).p (fam).bot) K)
    (φ : CF) (hU : ∀ (u : N) g, ct[φ] (u.val * g) = ct[φ] g)
    (b : Arel) (a : C(standardCompact F n, ℂ)) (v : FullLevi F B → ℂ)
    (hv : IsLeftInvariantUnder F M (rationalSubgroup F M) (v ∘ e))
    (hJoint : Continuous (fun p : A × Q => (fam).leviPairingIntegrand J ct[φ] p.1 (v ∘ e) p.2))
    (hBound : ∀ s : Set A, IsCompact s → ∃ D : ℝ, 0 ≤ D ∧
      ∀ g ∈ s, ∀ q : Q, ‖(fam).leviPairingIntegrand J ct[φ] g (v ∘ e) q‖ ≤ D) :
    (∫ y : M₁ × K, conj (compactAverageSlice F B a v
        (compactPointsMatrix F y.2) (e y.1.val)) * compactConstantTermSlice F B φ b y.2 y.1.val
        ∂(fam).leviCompactMeasure J hK) =
      ∫ k : K, conj (a (compactPointsMatrix F k)) *
        (fam).leviPairing J ct[φ] ((fam).relativeSplitPoint J b * k.val) (v ∘ e) ∂dK := by
  let g (k : K) := (fam).relativeSplitPoint J b * k.val
  let f (p : K × Q) :=
    normOneRationalRestriction (compactConstantTermSlice F B φ b p.1) p.2
  let unaveraged (p : K × Q) :=
    conj (a (compactPointsMatrix F p.1) * v (e p.2.out.val)) * f p
  let averaged (p : K × Q) :=
    conj (compactAverageSlice F B a v (compactPointsMatrix F p.1) (e p.2.out.val)) * f p
  let : IsFiniteMeasure dK := by
    let := compactHaarProbability_isProbabilityMeasure F G K hK.isCompact
    infer_instance
  let : IsFiniteMeasure dQ :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive
      F M ((fam).isCompatible J).levi.isConnectedReductive
  have hg : Continuous g := continuous_const.mul continuous_subtype_val
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have ha := a.continuous.comp (continuous_compactPointsMatrix F (n := n))
  have hUnaveraged (p : K × Q) :
      unaveraged p = conj (a (compactPointsMatrix F p.1)) *
        (fam).leviPairingIntegrand J ct[φ] (g p.1) (v ∘ e) p.2 := by
    change conj (a (compactPointsMatrix F p.1) * v (e p.2.out.val)) *
      compactConstantTermSlice F B φ b p.1 p.2.out.val =
      conj (a (compactPointsMatrix F p.1)) *
        (compactConstantTermSlice F B φ b p.1 p.2.out.val * conj (v (e p.2.out.val)))
    rw [map_mul]
    ac_rfl
  obtain ⟨D, -, hD⟩ := hBound (Set.range g) (isCompact_range hg)
  obtain ⟨E, hE⟩ := (isCompact_range ha.norm).bddAbove
  have hInt : Integrable unaveraged ((dK).prod dQ) := by
    apply (integrable_const (E * D)).mono'
    · have hcont : Continuous unaveraged :=
        ((Complex.continuous_conj.comp (ha.comp continuous_fst)).mul
          (hJoint.comp ((hg.comp continuous_fst).prodMk continuous_snd))).congr
          (fun p => (hUnaveraged p).symm)
      exact hcont.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => by
        rw [hUnaveraged, norm_mul, Complex.norm_conj]
        exact mul_le_mul (hE ⟨p.1, rfl⟩) (hD (g p.1) ⟨p.1, rfl⟩ p.2)
          (norm_nonneg _) ((norm_nonneg _).trans (hE ⟨p.1, rfl⟩))
  obtain ⟨hAvgInt, hAvg⟩ := blockCompactAveragePairing F B a v hv f
    (compactConstantTermSlice_covariance F B φ hU b) hInt
  let t (y : M₁ × K) : K × Q := (y.2, LeftCosetSpace.mk Γ y.1)
  have ht : MeasurePreserving t ((fam).leviCompactMeasure J hK) ((dK).prod dQ) :=
    ((MeasurePreserving.id dK).prod (LeftCosetSpace.measurePreserving_mk Γ Measure.haar
      (LeftCosetSpace.fundamentalDomain Γ (isDiscrete_rationalNormOneSubgroup F M)))).comp
        Measure.measurePreserving_swap
  have hPull : (∫ y, averaged (t y) ∂(fam).leviCompactMeasure J hK) =
      ∫ p, averaged p ∂(dK).prod dQ := by
    have hMeas : AEStronglyMeasurable averaged
        (Measure.map t ((fam).leviCompactMeasure J hK)) := ht.map_eq.symm ▸ hAvgInt.1
    rw [← integral_map ht.measurable.aemeasurable hMeas, ht.map_eq]
  calc
    _ = ∫ y, averaged (t y) ∂(fam).leviCompactMeasure J hK := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change _ = conj (compactAverageSlice F B a v (compactPointsMatrix F y.2)
          (e (LeftCosetSpace.mk Γ y.1).out.val)) *
            normOneRationalRestriction (compactConstantTermSlice F B φ b y.2)
              (LeftCosetSpace.mk Γ y.1)
        rw [normOneRationalRestriction_mk (compactConstantTermSlice_invariant F B φ b y.2)]
        have hr : IsLeftInvariantUnder F M (rationalSubgroup F M)
            (compactAverageSlice F B a v (compactPointsMatrix F y.2) ∘ e) := by
          intro r hr m
          simp only [Function.comp_apply, compactAverageSlice]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun h => by
            apply congrArg (fun z : ℂ =>
              a (compactIntersectionInclusion F B h * compactPointsMatrix F y.2) * z)
            have heq := hv r hr (m * (e).symm ((B.leviProjection (Adeles F) h.val)⁻¹))
            simpa only [Function.comp_apply, ← mul_assoc, map_mul,
              ContinuousMulEquiv.apply_symm_apply] using heq
        change _ = conj (normOneRationalRestriction
          (compactAverageSlice F B a v (compactPointsMatrix F y.2) ∘ e)
          (LeftCosetSpace.mk Γ y.1)) * _
        rw [normOneRationalRestriction_mk hr]
        rfl
    _ = ∫ p, averaged p ∂(dK).prod dQ := hPull
    _ = ∫ p, unaveraged p ∂(dK).prod dQ := hAvg
    _ = _ := by
      rw [integral_prod _ hInt]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun k => by
        simp only [hUnaveraged, integral_const_mul, leviPairing, g]

private theorem compactConstantTerm_invariant (φ : CF) :
    IsLeftInvariantUnder F G (rationalImage F parabolicMap) ct[φ] ∧
      ∀ (u : N) g, ct[φ] (u.val * g) = ct[φ] g := by
  have hφ : IsLeftInvariantUnder F G (rationalImage F parabolicMap) (evaluate F G φ) := by
    intro r hr g
    obtain ⟨q, rfl⟩ := rationalImage_le_rationalSubgroup parabolicMap hr
    exact φ.val.property q g
  obtain ⟨-, hP, hU⟩ := inducingConstantTermCovariance parabolicMap ((fam).iU J)
    ((fam).isUnipotentRadical J) _ φ.property hφ
  refine ⟨hP, fun u g => hU u.val ?_ g⟩
  obtain ⟨v, hv⟩ := AdelicSubgroupPoints.adelicRangeMap_surjective F ((fam).iU J ≫ parabolicMap) u
  exact ⟨v, congrArg Subtype.val hv⟩

/-- In the compact Iwasawa picture a scalar test with averaged Levi slices pairs
with a constant term by the corresponding unaveraged height and angular integral. -/
def GeneralLinearBlockCompactIwasawaPairingStatement : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧
    ∀ {s : ℕ} (rho : MatrixRepresentation G (Fin s)), 0 < s →
    ∀ (φ : CF), HasModerateGrowthFunction F G rho ct[φ] →
    ∀ (a : C(standardCompact F n, ℂ)) (v : FullLevi F B → ℂ),
    Continuous (v ∘ e) → IsLeftInvariantUnder F M (rationalSubgroup F M) (v ∘ e) →
    HasRapidDecayOnNormOneRepresentatives (((fam).l J ≫ parabolicMap) ≫ rho) (v ∘ e) →
    ∀ (test : A → ℂ) (weight : Arel → ℂ), Measurable test →
    IsLeftInvariantUnder F G (rationalImage F parabolicMap) test →
    (∀ (u : N) g, test (u.val * g) = test g) →
    (∀ (b : Arel) (m : M₁) (k : K),
      test (leviMap m.val * ((fam).relativeSplitPoint J b * k.val)) =
        weight b * compactAverageSlice F B a v (compactPointsMatrix F k) (e m.val)) →
    let f (g : A) := conj (test g) * ct[φ] g
    Integrable (fun q : QP => f q.out.val) dP →
    (∫ q : QP, f q.out.val ∂dP) = (c : ℝ) *
      ∫ x : X, ((fam).relativeSplitCoordinateDensity J x).toReal *
        (conj (weight (bₓ x)) * ∫ k : K, conj (a (compactPointsMatrix F k)) *
          (fam).leviPairing J ct[φ] ((fam).relativeSplitPoint J (bₓ x) * k.val) (v ∘ e) ∂dK)

theorem generalLinearBlockCompactIwasawaPairing :
    GeneralLinearBlockCompactIwasawaPairingStatement F B := by
  let hK := isIwasawaCompact_p F n (fam).bot
  obtain ⟨c, hc, hSplit⟩ := (fam).exists_integral_parabolicQuotient_eq_split J hK
  refine ⟨c, hc, ?_⟩
  intro s rho hs φ hGrowth a v hv hvInv hvDecay test weight ht htP htU htSlice f hf
  obtain ⟨hφP, hφU⟩ := compactConstantTerm_invariant F B φ
  obtain ⟨hJoint, hBound, -⟩ := (fam).leviPairingContinuity J rho hs φ
    (v ∘ e) hv hvInv hGrowth hvDecay
  have hfm : Measurable f :=
    (Complex.continuous_conj.measurable.comp ht).mul ((fam).continuous_constantTerm J φ).measurable
  have hfP : IsLeftInvariantUnder F G (rationalImage F parabolicMap) f := by
    intro r hr g
    change conj (test (r * g)) * ct[φ] (r * g) = conj (test g) * ct[φ] g
    rw [htP r hr, hφP r hr]
  have hfU (u : N) (g : A) : f (u.val * g) = f g := by
    change conj (test (u.val * g)) * ct[φ] (u.val * g) = conj (test g) * ct[φ] g
    rw [htU u g, hφU u g]
  obtain ⟨-, hEq⟩ := hSplit f hfm hfP hfU hf
  rw [hEq]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    congr 1
    rw [← integral_compactConstantTermSlice F B hK φ hφU (bₓ x) a v hvInv hJoint hBound,
      ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      have hCommute : Commute ((fam).relativeSplitPoint J (bₓ x)) (leviMap y.1.val) := by
        unfold relativeSplitPoint
        exact (positivePointMap_commute F M ((fam).A J) ((fam).a J)
          ((fam).isCompatible J).splitComponent.1.2 (bₓ x).val y.1.val).map leviMap
      dsimp only
      rw [← mul_assoc, hCommute.eq, mul_assoc]
      dsimp only [f, compactConstantTermSlice]
      rw [htSlice, map_mul, mul_assoc]

end Langlands.Automorphic.DiscreteHeckeIsolation
