import Langlands.Global.AdelicDiagonalLeviFaceIntegral
import Langlands.Global.AdelicWeakShellLeviModel
import Langlands.Global.AdelicSquareIntegrableInducedNormOne
import Langlands.Global.AdelicGroupPolish

/-! # Exact Levi model over the minimal characteristic shell -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors ArthurTruncation
  ArthurRelative AdelicSubgroupPoints PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p fam.bot) K)

attribute [local instance] isClosedImmersion_p

local notation "J" => fam.bot
local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "Γ" => parabolicRationalNormOneSubgroup (F := F) (fam.p J)
local notation "ΓM" => rationalNormOneSubgroup F M
local notation "Y" => LeftCosetSpace Γ
local notation "Q" => NormOneRationalQuotient F M
local notation "M₁" => normOneSubgroup F M
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "B" => relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)
local notation "e" => fam.relativeSplitCoordinatesEquiv J
local notation "dk" => compactHaarProbability F G K hK.isCompact
local notation "dm" => normOneRationalQuotientHaarMeasure F M
local notation "slice" => fam.normalizedCharacteristicShellLeviFunction J hK

private local instance minimalModelLeviAffineHom : IsAffineHom (M).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
private local instance minimalModelLeviAffine : IsAffine (M).X.left := fam.affineM J
private local instance minimalModelLeviFiniteType : LocallyOfFiniteType (M).X.hom := fam.finiteTypeM J

/-- The minimal Levi height region is its entire norm-one rational quotient. -/
theorem characteristicLeviHeightRegion_bot_eq_univ (T₀ Tp : V fam.T) :
    fam.characteristicLeviHeightRegion J hK T₀ Tp = univ := by
  refine eq_univ_of_forall fun q => ⟨q.out, ⟨fam.minimalHeight_normOneLevi_mem J hK q.out, ?_⟩,
    Quotient.out_eq q⟩
  simp only [show (J).val = ∅ from rfl, Set.mem_empty_iff_false, false_implies, implies_true]

private theorem continuous_minimalShellSlice {f : Y → ℂ} (hf : Continuous f) :
    Continuous (fun z : (X × K) × Q => slice f ((e).symm z.1.1) z.1.2 z.2) := by
  have hq := (show IsOpenQuotientMap (id : X × K → X × K) from IsOpenQuotientMap.id).prodMap
    (LeftCosetSpace.isOpenQuotientMap_mk ΓM)
  apply hq.continuous_comp_iff.mp
  change Continuous (fun z : (X × K) × M₁ => slice f ((e).symm z.1.1) z.1.2 (LeftCosetSpace.mk ΓM z.2))
  let a (z : (X × K) × M₁) := (e).symm z.1.1
  let ma (z : (X × K) × M₁) := positivePointMap F M (fam.A J) (fam.a J) (a z).val
  have hma : Continuous ma := (positivePointMap F M (fam.A J) (fam.a J)).continuous.comp
    (continuous_subtype_val.comp ((e).symm.continuous.comp (continuous_fst.comp continuous_fst)))
  let w (z : (X × K) × M₁) := fam.characteristicShellRepresentative J hK ((1, (a z, z.2)), z.1.2)
  have hwVal : Continuous (fun z => (w z).val) := by
    have he (z : (X × K) × M₁) : (w z).val =
        (map F M G (fam.l J ≫ fam.p J) (ma z) * map F M G (fam.l J ≫ fam.p J) z.2.val) * z.1.2.val := by
      dsimp only [w]
      rw [characteristicShellRepresentative_val, OneMemClass.coe_one, one_mul]
      rfl
    simp only [he]
    exact (((map F M G (fam.l J ≫ fam.p J)).continuous.comp hma).mul
      ((map F M G (fam.l J ≫ fam.p J)).continuous.comp (continuous_subtype_val.comp continuous_snd))).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  have hw : Continuous w := hwVal.subtype_mk fun z => (w z).property
  have hC : Continuous (fun z : (X × K) × M₁ => fam.halfModulus J (fam.relativeParabolicSplitPoint J (a z))) :=
    (InducedInnerProductIntegrable.continuous_parameterPower (halfModulusParameter F P)).comp
      ((map F M P (fam.l J)).continuous.comp hma)
  have hfun : (fun z : (X × K) × M₁ => slice f ((e).symm z.1.1) z.1.2 (LeftCosetSpace.mk ΓM z.2)) =
      fun z => (fam.halfModulus J (fam.relativeParabolicSplitPoint J (a z)) ^ 2)⁻¹ *
        f (LeftCosetSpace.mk Γ (w z)) := by
    funext z
    rw [normalizedCharacteristicShellLeviFunction, characteristicShellLeviCoordinates_mk,
      characteristicShellCoordinates_eq_mk]
  rw [hfun]
  exact ((hC.pow 2).inv₀ (fun z => pow_ne_zero _ (parameterPower_ne_zero _ _))).mul
    (hf.comp ((LeftCosetSpace.continuous_mk Γ).comp hw))

private theorem continuous_splitShell_fubini
    {X₁ X₂ X₃ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
    [T2Space X₁] [T2Space X₂] [T2Space X₃]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    [OpensMeasurableSpace X₁] [OpensMeasurableSpace X₂] [OpensMeasurableSpace X₃]
    [SecondCountableTopology X₁] [SecondCountableTopology X₂] [SecondCountableTopology X₃]
    [CompactSpace X₂] [CompactSpace X₃]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {μ₃ : Measure X₃}
    [IsFiniteMeasureOnCompacts μ₁] [SFinite μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃]
    {S C : Set X₁} (hC : IsCompact C) (hSC : S =ᵐ[μ₁] C)
    {f : (X₁ × X₂) × X₃ → ℂ} (hf : Continuous f) :
    (∀ᵐ k ∂μ₂, IntegrableOn (fun x => ∫ q, f ((x, k), q) ∂μ₃) S μ₁) ∧
    Integrable (fun k => ∫ x in S, ∫ q, f ((x, k), q) ∂μ₃ ∂μ₁) μ₂ ∧
    (∫ k, ∫ x in S, ∫ q, f ((x, k), q) ∂μ₃ ∂μ₁ ∂μ₂) =
      ∫ x in S, ∫ z : X₂ × X₃, f ((x, z.1), z.2) ∂(μ₂.prod μ₃) ∂μ₁ := by
  have hK₂ : IsCompact (univ : Set X₂) := isCompact_univ
  have hK₃ : IsCompact (univ : Set X₃) := isCompact_univ
  let dS := μ₁.restrict S
  have hInt : Integrable f ((dS.prod μ₂).prod μ₃) := by
    have h := hf.continuousOn.integrableOn_compact
      («μ» := (μ₁.prod μ₂).prod μ₃) ((hC.prod hK₂).prod hK₃)
    rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ, ← Measure.restrict_prod_eq_prod_univ,
      ← Measure.restrict_congr_set hSC] at h
    exact h
  let mean (x : X₁) (k : X₂) := ∫ q, f ((x, k), q) ∂μ₃
  have hMean : Integrable (Function.uncurry mean) (dS.prod μ₂) := hInt.integral_prod_left
  refine ⟨hMean.prod_left_ae, hMean.integral_prod_right, ?_⟩
  change (∫ k, ∫ x, mean x k ∂dS ∂μ₂) = _
  rw [← integral_integral_swap hMean]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hx : Continuous (fun z : X₂ × X₃ => f ((x, z.1), z.2)) :=
    hf.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hSlice : Integrable (fun z : X₂ × X₃ => f ((x, z.1), z.2)) (μ₂.prod μ₃) :=
    hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (integral_prod _ hSlice).symm

/-- On the minimal shell the full normalized Levi integral is the pointwise model.
Its integral over the split shell and the compact group equals the diagonal face
integral when the normalized pairing has the stated expansion. -/
def MinimalShellLeviModelIntegralsStatement : Prop :=
  ∀ {f : Y → ℂ}, Continuous f →
  ∀ (d : fam.UnitaryPairingExpansion J) (Tp S : V fam.T), Tp ∈ fam.coroots.realCorootSpan →
    (∀ y : X, (∫ z : K × Q, slice f ((e).symm y) z.1 z.2 ∂((dk).prod dm)) = d.eval y) →
    (∀ᵐ k ∂dk, IntegrableOn (fun y : X => ∫ q, slice f ((e).symm y) k q ∂dm)
      (fam.characteristicCorootSplitShell J Tp S)) ∧
    Integrable (fun k => ∫ y in fam.characteristicCorootSplitShell J Tp S,
      ∫ q, slice f ((e).symm y) k q ∂dm) dk ∧
    (∫ k, ∫ y in fam.characteristicCorootSplitShell J Tp S, ∫ q, slice f ((e).symm y) k q ∂dm ∂volume ∂dk) =
      d.relativeFaceIntegral (le_rfl : J ≤ J) Tp S

set_option maxHeartbeats 5200000 in
theorem minimalShellLeviModelIntegrals : fam.MinimalShellLeviModelIntegralsStatement hK := by
  intro f hf d Tp S hTp hEval
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : CompactSpace Q := fam.compactSpace_normOneRationalQuotient_bot
  let : SecondCountableTopology K :=
    inferInstanceAs (SecondCountableTopology (K : Set (AdelicGroupPoints F G)))
  let : IsProbabilityMeasure dk := compactHaarProbability_isProbabilityMeasure F G K hK.isCompact
  let : IsFiniteMeasure dm := isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F M
    (fam.isCompatible J).levi.isConnectedReductive
  let H (z : (X × K) × Q) := slice f ((e).symm z.1.1) z.1.2 z.2
  have hH : Continuous H := fam.continuous_minimalShellSlice hK hf
  obtain ⟨hCompact, hAE⟩ := fam.relativeSplitBaseChart J Tp S hTp
  let shell := fam.characteristicCorootSplitShell J Tp S
  obtain ⟨hIn, hOut, hFubini⟩ := continuous_splitShell_fubini (μ₁ := (volume : Measure X))
    (μ₂ := dk) (μ₃ := dm) (S := shell) hCompact hAE hH
  have hValue : (∫ y in shell, ∫ z : K × Q, H ((y, z.1), z.2) ∂((dk).prod dm)) =
      ∫ y in shell, d.eval y := integral_congr_ae (Eventually.of_forall hEval)
  exact ⟨hIn, hOut, hFubini.trans (hValue.trans
    (fam.relativeFaceIntegral_self_eq_integral J d Tp S hTp).symm)⟩

end Langlands.Global.StandardParabolicFamily
