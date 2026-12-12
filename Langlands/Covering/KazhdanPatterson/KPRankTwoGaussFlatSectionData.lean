import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussFlatTensor
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionSetting
import Langlands.Covering.KazhdanPatterson.KPSectionAverageFlatIntertwining
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceUnramifiedHeight

/-! # Finite Whittaker section data under flat deformation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField (IsTotallyComplex)
open KTheory Filter WeilHilbertSymbol
open Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open NormalizedTwoCocycle.Extension (inl projection)
open KPRankTwoGaussExpansion
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {S : Finset (FinitePlace K)}

local notation "D" => C.datum
local notation "V" => KTheory.NumberFieldPlace K
local notation "P" => Fin 2 → ℂ
local notation "E[" v "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D v)
local notation "Pr" => kpNumberFieldAdelicProjection D
local notation "H" => kpRankTwoWhittakerAdelicTorus D S
local notation "T" => kpRankTwoWhittakerLocalTorus D S
local notation "HB" => C.gaussAdelicTorus_le_borel (S := S)
local notation "O" => kpNumberFieldIntegralRings (K := K)

private theorem gaussAdelicTorus_le_torus : H ≤ kpAdelicTorusPreimage D :=
  kpAdelicLocalProduct_le_kpAdelicTorusPreimage D T (localTorus_le_preimage D S)

local notation "HT" => C.gaussAdelicTorus_le_torus (S := S)

private theorem gaussFiniteLocalEmbedding_mem_standardCompact (v : FinitePlace K) (x : E[.inl v])
    (hx : x.right ∈ GeneralLinearGroup.integralSubgroup (Fin 2) (O (.inl v))) :
    Pr ((D).localEmbedding (.inl v) x) ∈ standardCompact K 2 := by
  refine (mem_standardCompact_iff K 2 _).2 ⟨?_, ?_⟩
  · rw [infinite_kpNumberFieldAdelicProjection_localEmbedding]
    exact one_mem _
  · apply finite_mem_standardIntegral_of_forall_kpAdelicGLEval
    intro w
    by_cases hw : w = v
    · subst w
      rwa [kpAdelicGLEval_projection_localEmbedding_self]
    · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (fun h => hw (Sum.inl.inj h))]
      exact one_mem _

private theorem gaussWhittakerLevel_projection_mem_integral (levels : KPRankTwoWhittakerLevels D S)
    (v : FinitePlace K) {x : E[.inl v]} (hx : x ∈ KPRankTwoWhittakerLevels.localLevel D levels v) :
    x.right ∈ GeneralLinearGroup.integralSubgroup (Fin 2) (O (.inl v)) := by
  by_cases hv : v ∈ S
  · rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_left hv] at hx
    obtain ⟨y, rfl⟩ := hx
    change projection ((D).localCocycle (.inl v)) (levels.splitAt ⟨v, hv⟩ y) ∈ _
    rw [levels.projection_splitAt ⟨v, hv⟩ y]
    obtain ⟨g, _, hg⟩ := y.property
    rw [← hg]
    exact integralUnitsMap_mem _ g
  · rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_right hv] at hx
    have h := (((D).mem_liftedLevel_iff _ _).mp hx).2
    simpa only [adelicTameLinearLevel, ite_eq_left (levels.tameAway v hv)] using h

private theorem gaussLocalHeight_mul_compact (v : V) (ν : P) (z : E[v]) {k : E[v]}
    (hk : Pr ((D).localEmbedding v k) ∈ standardCompact K 2) :
    kpLocalEmbeddedIwasawaHeight D v ν (z * k) = kpLocalEmbeddedIwasawaHeight D v ν z := by
  unfold kpLocalEmbeddedIwasawaHeight kpLocalHeightCharacter
  rw [map_mul, map_mul]
  simp only [borelIwasawaHeightCharacter]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [show iwasawaNorm K 2 i (Pr ((D).localEmbedding v z) * Pr ((D).localEmbedding v k)) =
      iwasawaNorm K 2 i (Pr ((D).localEmbedding v z)) from
      iwasawaNorm_mul_right K 2 i _ ⟨_, hk⟩]

/-- The extension of the shifted inducing character to the rank-two Whittaker torus. -/
def gaussShiftedOmegaStar (ωStar : H →* ℂˣ) (ν : P) : H →* ℂˣ :=
  ωStar * borelTorusTwist HT ν

private theorem gaussTorusTwist_eq_one_of_compact (ν : P) (m : H)
    (hm : Pr m ∈ standardCompact K 2) : borelTorusTwist HT ν m = 1 := by
  obtain ⟨t, ht⟩ := mem_borelTorusPreimage_iff.mp (HT m.property)
  have hd : IsBorelIwasawaDiagonal (Pr m) t := by
    rw [ht]
    refine ⟨_, 1, ⟨(mul_one _).symm, (borelDiagonal K 2 t).property, one_mem _⟩, ?_⟩
    intro i
    simp only [diagonalMatrixUnits_val, Matrix.diagonal_apply_eq]
  apply Units.ext
  rw [Units.val_one, borelTorusTwist_apply HT ν ht,
    ← borelIwasawaHeightCharacter_eq_borelHeightCharacter ν hd,
    borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact ν hm]

/-- The shifted extension is trivial on the same lifted finite levels. -/
theorem gaussShiftedOmegaStar_isTrivialOnLevels (levels : KPRankTwoWhittakerLevels D S)
    {ωStar : H →* ℂˣ} (hω : IsTrivialOnKPRankTwoWhittakerLevels D levels ωStar) (ν : P) :
    IsTrivialOnKPRankTwoWhittakerLevels D levels (C.gaussShiftedOmegaStar ωStar ν) := by
  intro v x hx
  let m : H := ⟨(letI := Classical.decEq V; (D).localEmbedding (.inl v) x.val), hx⟩
  have hm := C.gaussFiniteLocalEmbedding_mem_standardCompact v x.val
    (C.gaussWhittakerLevel_projection_mem_integral levels v x.property)
  have hm' : Pr m ∈ standardCompact K 2 := by
    change Pr (letI := Classical.decEq V; (D).localEmbedding (.inl v) x.val) ∈ standardCompact K 2
    rwa [localEmbedding_decEq D (Classical.decEq V) inferInstance]
  have hωm : ωStar m = 1 := hω v x hx
  change ωStar m * borelTorusTwist HT ν m = 1
  rw [hωm, C.gaussTorusTwist_eq_one_of_compact ν m hm', one_mul]

variable [IsTotallyComplex K]
  {ψ : AddChar (Adeles K) Circle} {X : K} {ε : rootsOfUnity n K →* ℂˣ}
  {χ : HeckeCharacter K} {σ : ℝ}

local notation "InductionData" => KPRankTwoGaussWhittakerInduction C S ψ X ε
  (fun v => localUpper D (Sum.inl v)) (fun v => C.gaussWeylLift (Sum.inl v)) χ σ

/-- The shifted torus and power-center characters still satisfy the extension condition. -/
theorem gaussShiftedOmegaStar_isExtension (I : InductionData) (ν : P) :
    letI := C.localTopology
    IsKPRankTwoWhittakerExtension D I.levels C.rationalLift (kpEisensteinTwist D 0 ν I.omega)
      (C.gaussShiftedOmegaStar I.omegaStar ν) := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  obtain ⟨hle, hStar⟩ := I.isExtension.1
  exact ⟨⟨hle, IsKPStarCharacter.twist D 0 C.isOpen_liftedLevel C.isLocalHomeomorph_projection
    C.rationalLift C.projection_rationalLift HT hStar ν⟩,
    C.gaussShiftedOmegaStar_isTrivialOnLevels I.levels I.isExtension.2 ν⟩

set_option maxHeartbeats 1200000 in
/-- Flat deformation preserves the support condition, right invariance, and normalization of the
finite Whittaker test vectors. -/
theorem gaussFlatWhittakerTestFamily (levels : KPRankTwoWhittakerLevels D S)
    {F : ∀ v : V, E[v] → ℂ} (ν : P)
    (hF : letI := C.localTopology
      IsKPRankTwoWhittakerTestFamily D C.gaussUnipotentFamily levels
        (fun v => C.gaussWeylLift (.inl v.val)) F) :
    letI := C.localTopology
    IsKPRankTwoWhittakerTestFamily D C.gaussUnipotentFamily levels
      (fun v => C.gaussWeylLift (.inl v.val)) (kpFlatLocalTensorFactor D F ν) := by
  let _ := C.localTopology
  refine ⟨?_, ?_, ?_⟩
  · intro v k hk g
    have hcompact := C.gaussFiniteLocalEmbedding_mem_standardCompact v k
      (C.gaussWhittakerLevel_projection_mem_integral levels v hk)
    change kpLocalEmbeddedIwasawaHeight D (.inl v) ν (g * k) * F (.inl v) (g * k) =
      kpLocalEmbeddedIwasawaHeight D (.inl v) ν g * F (.inl v) g
    rw [C.gaussLocalHeight_mul_compact (.inl v) ν g hcompact, hF.1 v k hk g]
  · intro v hv
    rw [kpFlatLocalTensorFactor, kpLocalEmbeddedIwasawaHeight_eq_one_of_mem_liftedLevel D (.inl v) ν
      ((D).liftedLevel (.inl v)).one_mem, hF.2.1 v hv, mul_one]
  · intro v
    refine ⟨(hF.2.2 v).1, ?_, ?_⟩
    · have h := C.gaussFiniteLocalEmbedding_mem_standardCompact v.val (C.gaussWeylLift (.inl v.val)) (by
        change projection ((D).localCocycle (.inl v.val)) (C.gaussWeylLift (.inl v.val)) ∈ _
        rw [C.projection_gaussWeylLift]
        exact permutation_mem_integralSubgroup _ _)
      rw [kpFlatLocalTensorFactor, kpLocalEmbeddedIwasawaHeight, kpLocalHeightCharacter,
        borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact ν h, (hF.2.2 v).2.1, mul_one]
    · intro g hg
      apply (hF.2.2 v).2.2 g
      intro hzero
      exact hg (by rw [kpFlatLocalTensorFactor, hzero, mul_zero])

private theorem gaussRestrictedTensor_ne_zero (levels : KPRankTwoWhittakerLevels D S)
    {F : ∀ v : V, E[v] → ℂ} (hF : (D).IsGenuineLocalFactors ε F)
    (htest : letI := C.localTopology
      IsKPRankTwoWhittakerTestFamily D C.gaussUnipotentFamily levels
        (fun v => C.gaussWeylLift (.inl v.val)) F)
    (hne : ∀ p : NumberField.InfinitePlace K, ∃ z, F (.inr p) z ≠ 0) :
    ∃ x : (D).RestrictedLocalCovers, (D).restrictedTensor F ((D).coverMap x) ≠ 0 := by
  let _ := C.localTopology
  choose z hz using hne
  let x : ∀ v : V, E[v] := Sum.rec
    (fun v => if v ∈ S then C.gaussWeylLift (.inl v) else 1) z
  have hx : ∀ᶠ v in cofinite, x v ∈ (D).liftedLevel v := by
    filter_upwards [(gaussWhittakerTensorPlaces S).finite_toSet.compl_mem_cofinite] with v hv
    rcases v with v | p
    · have h : v ∉ S := by simpa using hv
      change (if v ∈ S then C.gaussWeylLift (.inl v) else 1) ∈ (D).liftedLevel (.inl v)
      rw [ite_eq_right h]
      exact one_mem _
    · exact (hv (inr_mem_gaussWhittakerTensorPlaces p)).elim
  let x₀ : (D).RestrictedLocalCovers := ⟨x, hx⟩
  refine ⟨x₀, ?_⟩
  rw [hF.restrictedTensor_coverMap x₀]
  apply finprod_ne_zero
  rintro (v | p)
  · change F (.inl v) (if v ∈ S then C.gaussWeylLift (.inl v) else 1) ≠ 0
    by_cases h : v ∈ S
    · rw [ite_eq_left h, (htest.2.2 ⟨v, h⟩).2.1]
      exact one_ne_zero
    · rw [ite_eq_right h, htest.2.1 v h]
      exact one_ne_zero
  · exact hz p

set_option maxHeartbeats 1200000 in
/-- The flat tensor with the shifted torus character gives the finite data of the Gauss sum
expansion at each spectral parameter. -/
def gaussWhittakerFlatSectionData (I : InductionData) {F : ∀ v : V, E[v] → ℂ} (ν : P)
    (hF : (D).IsGenuineLocalFactors ε F)
    (htest : letI := C.localTopology
      IsKPRankTwoWhittakerTestFamily D C.gaussUnipotentFamily I.levels
        (fun v => C.gaussWeylLift (.inl v.val)) F)
    (hf : letI := C.localTopology; letI := (D).adelicTopology
      (D).restrictedTensor F ∈ borelInducedFunctions Pr C.gaussUnipotentFamily H HB I.omegaStar)
    (hne : ∀ p : NumberField.InfinitePlace K, ∃ z, F (.inr p) z ≠ 0) : SectionData D S := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let _ := (D).adelicTopology
  let f := flatBorelFamily Pr ((D).restrictedTensor F) ν
  let Fν := kpFlatLocalTensorFactor D F ν
  let ωStar := C.gaussShiftedOmegaStar I.omegaStar ν
  have hFν := C.gaussFlatLocalTensorFactor_isGenuine hF ν
  have htestν := C.gaussFlatWhittakerTestFamily I.levels ν htest
  have hlaw : IsBorelInducedLaw Pr C.gaussUnipotentFamily H HB ωStar f :=
    isBorelInducedLaw_of_isFlatBorelFamily C.gaussUnipotentFamily HB HT hf.2.2.2
      (isFlatBorelFamily_flatBorelFamily Pr ((D).restrictedTensor F)) ν
  let B : Set V := {v | ¬ ∀ k ∈ (D).liftedLevel v, Fν v k = 1}
  have hB : B.Finite := eventually_cofinite.mp hFν.eventually_eq_one
  have hlevel : ∀ v ∉ B, ∀ k ∈ (D).liftedLevel v, Fν v k = 1 := fun _ hv => not_not.mp hv
  have hprod (x : (D).RestrictedLocalCovers) : f ((D).coverMap x) = ∏ᶠ j, Fν j (x j) := by
    let B₀ : Set V := {v | ¬ ∀ k ∈ (D).liftedLevel v, F v k = 1}
    have hB₀ : B₀.Finite := eventually_cofinite.mp hF.eventually_eq_one
    exact flatBorelFamily_coverMap_eq_finprod D ν F hB₀ (fun _ hv => not_not.mp hv)
      hF.restrictedTensor_coverMap x
  have hneν (p : NumberField.InfinitePlace K) : ∃ z, Fν (.inr p) z ≠ 0 := by
    obtain ⟨z, hz⟩ := hne p
    exact ⟨z, mul_ne_zero (Complex.exp_ne_zero _) hz⟩
  have hnonzero : ∃ x : (D).RestrictedLocalCovers, f ((D).coverMap x) ≠ 0 := by
    obtain ⟨x, hx⟩ := C.gaussRestrictedTensor_ne_zero I.levels hFν htestν hneν
    refine ⟨x, ?_⟩
    rw [hprod x, ← hFν.restrictedTensor_coverMap x]
    exact hx
  have hExt := C.gaussShiftedOmegaStar_isExtension I ν
  have hε (a : rootsOfUnity n K) (ha : inl (D).cocycle a ∈ H) : ωStar ⟨_, ha⟩ = ε a := by
    obtain ⟨_, hStar⟩ := hExt.1
    have hω := IsKPEisensteinCharacter.twist D 0 C.isOpen_liftedLevel C.isLocalHomeomorph_projection
      C.projection_rationalLift I.isWhittakerCharacter.2.1 ν
    exact (hStar.2.1 ⟨_, inl_mem_kpPowerCenterPreimage D 0 a⟩).trans (hω.2.1 a)
  exact {
    L := I.levels
    hB := HB
    ωStar := ωStar
    ε := ε
    F := Fν
    u v := localUpper D (.inl v)
    w₀ v := C.gaussWeylLift (.inl v)
    hε := hε
    hFtorus v y g hy := by
      rw [weight_of_mem' D S HB ωStar hy]
      exact (D).local_left_law Fν hB hlevel f hprod hnonzero (.inl v) y _
        (hlaw.1 (kpLocalSubgroupEmbedding D T (.inl v) ⟨y, hy⟩)) g
    hFright := htestν.1
    hu v x := (C.projection_gaussLocalUpper (.inl v) x).trans (Units.ext rfl)
    hw₀ v := C.projection_gaussWeylLift (.inl v)
    hFunip v y g := by
      obtain ⟨b, hb⟩ := C.gaussLocalUpper_mem_whittakerLocalUnipotent (.inl v) y
      rw [localEmbedding_decEq D _ inferInstance] at hb
      simpa only [one_mul] using (D).local_left_law Fν hB hlevel f hprod hnonzero (.inl v)
        (localUpper D (.inl v) y) 1 (fun e => by rw [← hb, hlaw.2 rfl b e, one_mul]) g
    hL := hExt.2
    hεinj := I.isWhittakerCharacter.1
    hF1 := htestν.2.1
    hw₀L v hv := C.gaussWeylLift_mem_liftedLevel v (I.levels.tameAway v hv) }

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
