import Langlands.Covering.KazhdanPatterson.KPCoverCompactTraceLocalization
import Langlands.Representation.Smooth.FixedVectors.OrderProof

/-! # Uniform compact trace localization at fixed level -/

noncomputable section

namespace Langlands.KazhdanPatterson

universe u v uW

open BaseChange MeasureTheory Measure HarmonicAnalysis UnitConjugation Character Set Function
  Metric _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
section Witness

attribute [local instance] trivialCoefficientAction

variable {F : Type u} {A : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup A] [CharZero F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : ProperSpace F :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {R : Type v} [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R]
  {κ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection κ)} {s : κ.Extension}
  (B : CoverSemisimpleSlice (F := F) κ D s)

local notation "α" => unitConjugationAlgEquiv (F := F) (projection κ s)
local notation "S" => adjointFixedAlgebra α
local notation "G" => κ.Extension

namespace CoverSemisimpleSlice

variable [IsUltrametricDist R]
private local instance : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : R => x ∈ S)
private local instance : ProperSpace S := FiniteDimensional.proper F S

variable [ProperSpace R] [SecondCountableTopology R] [CompactOpenExhaustion R]
  [MeasurableSpace R] [BorelSpace R] [MeasurableSpace Rˣ] [BorelSpace Rˣ]

local notation "L(" h ")" => OpenAddSubgroup.toAddSubgroup
  (IsUltrametricDist.closedBall_openAddSubgroup R h)

/-- The smoothing constants are independent of the representation and descent data. -/
private def HasUniformTraceWitness [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (S)ˣ]
    [BorelSpace (S)ˣ] (ρ : Measure S) [ρ.IsAddHaarMeasure]
    {e : R → R → ℂ} (he : IsSelfDualBicharacter e) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  ∀ [SecondCountableTopology G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant],
  ExponentialProductStraighteningStatement F R →
  (∀ k : Rˣ, ∀ x z, e (conjugationHomeomorph k x) (conjugationHomeomorph k z) = e x z) →
  ∃ (c : ℝ) (hc : 1 ≤ c), ∃ ε > (0 : ℝ), ∃ d > (0 : ℝ), max 1 ‖(1 : R)‖ * (c * ε) < 1 ∧
  ∀ {W : Type uW} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W) (hπ : IsAdmissible π)
    (P : SchwartzBruhat (G × B.domain) →ₗ[ℂ] SchwartzBruhat G) (T : Distribution B.domain),
  π.IsIrreducible →
  SchwartzBruhat.IsTestPushforward (ν.prod (ρ.comap (Subtype.val : B.domain → S))) ν
    B.conjugation P →
  (Character.distribution ν π hπ).comp P = Distribution.tensor (Distribution.ofMeasure ν) T →
    ∀ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) (hcr : c * r < 1), r ≤ ε →
    ∀ (t : ℝ) (ht : 0 < t) (ht₁ : t < 1), t ≤ d →
    ∀ (hrK : (normUnitCongruence (R := R) hr.le hr₁ : Set Rˣ) ⊆ D.base)
      (htK : (normUnitCongruence (R := R) ht.le ht₁ : Set Rˣ) ⊆ D.base)
      (htU : closedBall (0 : S) t ⊆ B.splitDomain),
      let K₀ := normUnitOpenSubgroup (A := R) hr hr₁
      let K' := coverNormUnit D hr hr₁
      let hK' := isCompact_coverNormUnit D hr hr₁ hrK
      let E := coverNormUnitEquiv D hr hr₁ hrK
      let Br := normUnitCongruence (R := R) (mul_nonneg (zero_le_one.trans hc) hr.le) hcr
      let M := normUnitCongruence (R := S) ht.le ht₁
      let ι := D.lift.comp (subgroupNormSliceHom α D.base.toSubgroup ht ht₁ htK)
      let hι : Continuous ι := D.isOpenEmbedding_lift.continuous.comp
        (continuous_subgroupNormSliceHom α D.base.toSubgroup ht ht₁ htK)
      let J := K'.comap ι hι
      letI : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence ht.le ht₁)
      let hb := B.isOpenEmbedding_normSlice ht ht₁ (htU.trans B.splitDomain_subset)
      ∀ (σ : SmoothRep.{0, v, v} ℂ M) [FiniteDimensional ℂ σ],
        T (openEmbeddingTestExtension hb (compactTraceTest σ.representation σ.isSmooth)) ≠ 0 →
        ∃ (z : R) (O : Finset (AddChar L(hr) ℂ)) (τ : SmoothRep.{0, v, v} ℂ K')
          (hFD : FiniteDimensional ℂ τ),
          (O : Set (AddChar L(hr) ℂ)) = latticeCharacterOrbit he L(hr) Br z ∧
          (∀ (x : L(hr)) (k : K₀), (k.val : R) = NormedSpace.exp (x : R) →
            τ.representation.character (E k) = ∑ χ ∈ O, χ x) ∧
          (∃ A₁ : Representation.IntertwiningMap (τ.representation.comp (compactSliceRestriction K' ι hι))
            (σ.representation.comp J.toSubgroup.subtype), A₁ ≠ 0) ∧
          letI : FiniteDimensional ℂ τ := hFD
          ∃ m : M,
            let y := s * ι m
            let J' := conjugateIntersection K' K' y
            (Character.distribution ν π hπ) (compactTraceCosetTest K' hK' τ.representation τ.isSmooth y) ≠ 0 ∧
            (∃ A₂ : Representation.IntertwiningMap (τ.representation.comp J'.toSubgroup.subtype)
              (τ.representation.comp (conjugateIntersectionTransport K' K' y)), A₂ ≠ 0) ∧
            ∀ K₁ : OpenSubgroup G, fixedVectors π K₁.toSubgroup ≠ ⊥ →
              ∃ g : G, fixedVectors τ.representation (conjugateIntersection K₁ K' g).toSubgroup ≠ ⊥


set_option maxHeartbeats 6500000 in
private theorem uniformTraceWitness [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (S)ˣ]
    [BorelSpace (S)ˣ] (ρ : Measure S) [ρ.IsAddHaarMeasure]
    {e : R → R → ℂ} (he : IsSelfDualBicharacter e) :
    HasUniformTraceWitness.{u, v, uW} B ρ he := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  intro _ _ _ _ _ ν _ _ hStraighten hInv
  obtain ⟨c, hc, ε, hε, hsmall, hSmooth⟩ :=
    coverNormTraceSmoothing (F := F) D he (Measure.addHaar : Measure R) ν hStraighten hInv
  obtain ⟨d, hd, hHaar⟩ := exponentialCongruenceHaar (F := F) (A := S)
  refine ⟨c, hc, ε, hε, d, hd, hsmall,
    fun {W} _ _ π hπ P T hirr hP hT r hr hr₁ hcr hrε t ht ht₁ htd hrK htK htU => ?_⟩
  let Δ := Character.distribution ν π hπ
  let K' := coverNormUnit D hr hr₁
  let hK' := isCompact_coverNormUnit D hr hr₁ hrK
  let M := normUnitCongruence (R := S) ht.le ht₁
  let ι := D.lift.comp (subgroupNormSliceHom α D.base.toSubgroup ht ht₁ htK)
  have hι : Continuous ι := D.isOpenEmbedding_lift.continuous.comp
        (continuous_subgroupNormSliceHom α D.base.toSubgroup ht ht₁ htK)
  let hb := B.isOpenEmbedding_normSlice ht ht₁ (htU.trans B.splitDomain_subset)
  let : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence ht.le ht₁)
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology B.domain := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology M := hb.isEmbedding.secondCountableTopology
  let ω := ρ.comap (normUnitCoordinate (A := S) ht.le ht₁)
  obtain ⟨_, _, hM⟩ := hHaar t ht ht₁ htd
  let : ω.IsHaarMeasure := (hM ρ).1
  obtain ⟨Q, hQ, hEval⟩ :=
    B.compactPushforward ρ ν P Δ T hP hT K' ht ht₁ htK htU
  let νK := ν.comap (Subtype.val : K' → G)
  let : νK.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) (f := K'.toSubgroup.subtype)
    ν K'.isOpen.isOpenEmbedding_subtypeVal
  let : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
  let f₀ : SchwartzBruhat K' :=
    ⟨fun _ => 1, IsLocallyConstant.const 1, HasCompactSupport.of_compactSpace _⟩
  have hvol : (νK.real univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (ne_of_gt (isOpen_univ.measure_pos νK ⟨1, mem_univ _⟩))
      isCompact_univ.measure_ne_top).ne'
  have hconst : (∫ k : K', f₀ k ∂νK) = (νK.real univ : ℂ) := by
    change (∫ _ : K', (1 : ℂ) ∂νK) = _
    rw [integral_const, Complex.real_smul, mul_one]
  have hD : Distribution.IsConjugationInvariant Δ := distribution_isConjugationInvariant ν π hπ
  change ∀ (σ : SmoothRep.{0, v, v} ℂ M) [FiniteDimensional ℂ σ],
    T (openEmbeddingTestExtension hb (compactTraceTest σ.representation σ.isSmooth)) ≠ 0 → _
  intro σ hσ hNZ
  let g := compactTraceTest σ.representation σ.isSmooth
  let f := compactSliceTraceTest K' hK' σ.representation σ.isSmooth
  have hF : Δ (Q f) ≠ 0 := by
    change Δ (Q (SchwartzBruhat.tensor f₀ g)) ≠ 0
    have h := hEval f₀ g
    change Δ (Q (SchwartzBruhat.tensor f₀ g)) =
      (∫ k : K', f₀ k ∂νK) * T (openEmbeddingTestExtension hb g) at h
    rw [h, hconst]
    exact mul_ne_zero hvol hNZ
  obtain ⟨_, _, _, I, S₀, z, O, τ, hFD, a, _, hOrbit, hChar, hFixed⟩ :=
    hSmooth r hr hr₁ hcr hrε hrK (Q f)
  let : ∀ k, FiniteDimensional ℂ (τ k) := hFD
  obtain ⟨j₀, hj₀, hInter, m, hm⟩ := compactTraceDescentWitness_of_finiteSmoothing K' hK' ν ω
    ι hι s Q Δ σ.representation σ.isSmooth S₀ (fun j₁ => (τ j₁ : Type v))
      (fun j₁ => (τ j₁).representation)
      (fun j₁ => (τ j₁).isSmooth) (fun _ => a) hQ hD hFixed hF
  let τ₀ := (τ j₀).representation
  let hτ₀ := (τ j₀).isSmooth
  let y := s * ι m
  refine ⟨z j₀, O j₀, τ j₀, hFD j₀, hOrbit j₀ hj₀, hChar j₀ hj₀, hInter, m, hm, ?_, ?_⟩
  · exact compactTraceSelfIntertwining K' hK' τ₀ hτ₀ Δ y hD hm
  · exact fun K₁ hK₁ => compactTypeAdmissibility K₁ K' hK' ν π hπ τ₀ hτ₀ hirr hK₁ y hm

end CoverSemisimpleSlice

end Witness

local notation "L(" A "," h ")" => OpenAddSubgroup.toAddSubgroup
  (IsUltrametricDist.closedBall_openAddSubgroup A h)

/-- Conjugation by a norm congruence unit of small radius preserves the annihilator of a closed
ball under a conjugation-invariant self-dual bicharacter. -/
private theorem normCongruence_preserves_dual {A : Type*} [NormedRing A] [IsUltrametricDist A]
    {e : A → A → ℂ} (he : IsSelfDualBicharacter e)
    (hinv : ∀ k : Aˣ, ∀ x z, e (conjugationHomeomorph k x) (conjugationHomeomorph k z) = e x z)
    {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hq₁ : q < 1) (hsmall : max 1 ‖(1 : A)‖ * q < 1) :
    ∀ k ∈ normUnitCongruence (R := A) hq hq₁,
      ∀ z ∈ he.annihilator (L(A, hr) : Set A),
        conjugationHomeomorph k z ∈ he.annihilator (L(A, hr) : Set A) := by
  intro k hk z hz
  apply he.mem_annihilator.mpr
  intro x hx
  let w := conjugationHomeomorph k⁻¹ x
  have hw : w ∈ L(A, hr) := by
    change dist w 0 ≤ r
    rw [dist_zero_right, norm_conjugation_eq_of_mem_normUnitCongruence hq hq₁ hsmall
      ((normUnitCongruence hq hq₁).inv_mem hk)]
    exact dist_zero_right x ▸ hx
  have hcancel : conjugationHomeomorph k w = x := by
    rw [show w = conjugationHomeomorph k⁻¹ x from rfl, ← conjugationHomeomorph_mul,
      mul_inv_cancel, conjugationHomeomorph_one]
  rw [← hcancel, hinv]
  exact he.mem_annihilator.mp hz w hw

attribute [local instance] trivialCoefficientAction

variable {F : Type u} {C₀ : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup C₀] [CharZero F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : ProperSpace F :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  {κ : CentralTwoCocycle Aˣ C₀} {D : LocalSplitData (projection κ)} {s : κ.Extension}
  (B₀ : CoverSemisimpleSlice (F := F) κ D s)

local notation "α" => unitConjugationAlgEquiv (F := F) (projection κ s)
local notation "S" => adjointFixedAlgebra α
local notation "G" => κ.Extension

namespace CoverSemisimpleSlice

variable [IsUltrametricDist A]
private local instance : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : A => x ∈ S)
private local instance : ProperSpace S := FiniteDimensional.proper F S

variable [ProperSpace A] [SecondCountableTopology A] [CompactOpenExhaustion A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

omit [SecondCountableTopology A] [CompactOpenExhaustion A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem exists_coverNormUnit_below (D : LocalSplitData (projection κ))
    (ε : ℝ) (hε : 0 < ε) :
    letI := D.topology
    ∀ U : OpenSubgroup G, ∃ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1), r ≤ ε ∧
      (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) ⊆ D.base ∧ coverNormUnit D hr hr₁ ≤ U := by
  let := D.topology
  intro U
  have hV : Subtype.val '' (D.lift ⁻¹' (U : Set G)) ∈ 𝓝 (1 : Aˣ) :=
    (D.base.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage D.isOpenEmbedding_lift.continuous)).mem_nhds
      ⟨1, show D.lift 1 ∈ U by rw [map_one]; exact U.one_mem, rfl⟩
  obtain ⟨s, hs, hs₁, hsU⟩ := exists_normUnitCongruence_subset hV
  let r := min s ε
  have hr : 0 < r := lt_min hs hε
  have hr₁ : r < 1 := (min_le_left _ _).trans_lt hs₁
  have hrU : ∀ x : Aˣ, ‖(x : A) - 1‖ ≤ r → x ∈ Subtype.val '' (D.lift ⁻¹' (U : Set G)) :=
    fun x hx => hsU (hx.trans (min_le_left _ _))
  have hrK : (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) ⊆ D.base := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := hrU x hx
    exact k.property
  refine ⟨r, hr, hr₁, min_le_right _ _, hrK, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨k, hkU, hk⟩ := hrU g.val hg
  exact (show k = g from Subtype.ext hk) ▸ (show D.lift k ∈ U from hkU)

/-- One pair of bounds for every irreducible admissible representation with
nonzero `U`-fixed vectors and every compatible descent to the slice. -/
def HasUniformTraceLocalization [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (S)ˣ]
    [BorelSpace (S)ˣ] (ρ : Measure S) [ρ.IsAddHaarMeasure]
    (ψ : UnitaryAdditiveCharacter F) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  ∀ [SecondCountableTopology G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (U : OpenSubgroup G),
  HasSmallLiftConjugation D →
  Module.End.IsSemisimple (α).toLinearMap →
  ExponentialProductStraighteningStatement F A →
  let eA := pairingCharacter ψ (Langlands.Algebra.regularTraceForm F A)
  let eS := pairingCharacter ψ (adjointFixedTracePairing α)
  IsSelfDualBicharacter eA → ∀ heS : IsSelfDualBicharacter eS,
  ∀ (d : F), 1 < ‖d‖ → ∀ (V : Set S), IsOpen V →
  (∀ x : S, 1 / ‖d‖ ≤ ‖x‖ → ‖x‖ ≤ 1 → IsNilpotent x → x ∈ V) →
  ∃ ε > (0 : ℝ), ∃ b > (0 : ℝ),
  ∀ {W : Type uW} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W) (hπ : IsAdmissible π)
    (P : SchwartzBruhat (G × B₀.domain) →ₗ[ℂ] SchwartzBruhat G) (T : Distribution B₀.domain),
  π.IsIrreducible → fixedVectors π U.toSubgroup ≠ ⊥ →
  SchwartzBruhat.IsTestPushforward (ν.prod (ρ.comap (Subtype.val : B₀.domain → S))) ν
    B₀.conjugation P →
  (Character.distribution ν π hπ).comp P = Distribution.tensor (Distribution.ofMeasure ν) T →
    ∀ (t : ℝ) (ht : 0 < t) (ht₁ : t < 1), t ≤ ε →
    ∀ (_htK : (normUnitCongruence (R := A) ht.le ht₁ : Set Aˣ) ⊆ D.base)
      (htU : closedBall (0 : S) t ⊆ B₀.splitDomain),
      let M := normUnitCongruence (R := S) ht.le ht₁
      letI : CompactSpace M :=
        isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence ht.le ht₁)
      let hb := B₀.isOpenEmbedding_normSlice ht ht₁ (htU.trans B₀.splitDomain_subset)
      ∀ (Z : S) (B : Subgroup Sˣ) (O : Finset (AddChar L(S, ht) ℂ))
        (τ : SmoothRep.{0, v, v} ℂ M) [FiniteDimensional ℂ τ],
      (O : Set (AddChar L(S, ht) ℂ)) = latticeCharacterOrbit heS L(S, ht) B Z →
      (∀ (x : L(S, ht)) (k : M), (k.val : S) = NormedSpace.exp (x : S) →
        τ.representation.character k = ∑ χ ∈ O, χ x) →
      T (openEmbeddingTestExtension hb (compactTraceTest τ.representation τ.isSmooth)) ≠ 0 →
      ∃ Y ∈ conjugationCosetOrbit B (heS.annihilator (L(S, ht) : Set S)) Z,
        b < ‖Y‖ → ∃ a : F, a ≠ 0 ∧ 1 / ‖d‖ ≤ ‖a • Y‖ ∧ ‖a • Y‖ ≤ 1 ∧ a • Y ∈ V

set_option maxHeartbeats 8500000 in
theorem uniformTraceLocalization [IsSemisimpleRing A] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (S)ˣ] [BorelSpace (S)ˣ] (ρ : Measure S) [ρ.IsAddHaarMeasure]
    (ψ : UnitaryAdditiveCharacter F) :
    HasUniformTraceLocalization.{u, v, uW} B₀ ρ ψ := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  intro _ _ _ _ _ ν _ _ U hconj hα hStraighten eA eS heA heS d hd V hV hNil
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : CompactOpenExhaustion S := compactOpenExhaustion_of_ultrametric S
  have hBA : IsInvariantPairing (Langlands.Algebra.regularTraceForm F A) :=
    isInvariantPairing_regularTraceForm
  have heAInv (k : Aˣ) (x z : A) :
      eA (conjugationHomeomorph k x) (conjugationHomeomorph k z) = eA x z :=
    congrArg (fun a : F => ψ.complex a) (hBA.conj_invariant k x z)
  obtain ⟨p, C, hC, hpS, hpId, hpα, hTrans⟩ := semisimpleTransverseEstimate α hα
  let pr : A →ₗ[F] S := p.toLinearMap.codRestrict (adjointFixedAlgebra α).toSubmodule hpS
  let Q : A →L[F] S := pr.toContinuousLinearMap
  have hQ (x : A) : (Q x).val = p x := rfl
  have hpFix (x : S) : pr x.val = x := Subtype.ext (hpId x.val x.property)
  have hpInv (x : A) : pr (α x) = pr x := Subtype.ext (hpα x)
  have hAdj (x : A) (y : S) : eS (Q x) y = eA x y.val :=
    congrArg (fun a : F => ψ.complex a) (fixedTraceProjection α pr hpFix hpInv x y)
  obtain ⟨c, hc, ε₀, hε₀, dM, hdM, hsmall, hWitness⟩ :=
    B₀.uniformTraceWitness.{u,v,uW} ρ heA ν hStraighten heAInv
  obtain ⟨εS, hεS, εG, hεG, hSlice⟩ :=
    coverSliceNormOrbitMatching.{u, v, v, v, v} D (adjointFixedAlgebra α).val
      Q.toLinearMap.toAddMonoidHom heS heA Q.continuous hAdj
  obtain ⟨εI, hεI, hSelf⟩ := coverConjugateNormOrbitMatching.{u, v, v, v} (F := F) D heA hconj
  obtain ⟨εF, hεF, hFixed⟩ := coverConjugateNormFixedOrbit.{u, v, v} (F := F) D heA hconj
  obtain ⟨r₀, hr₀, hr₀₁, hr₀ε, hr₀K, hKU⟩ := exists_coverNormUnit_below D εF hεF U
  obtain ⟨εK, hεK, hεKsub⟩ := exists_normUnitCongruence_subset_subgroup D.base.toSubgroup D.base.isOpen
  let L₀ := L(A, hr₀)
  let D₀ := heA.annihilator (L₀ : Set A)
  have hD₀ : IsCompact (D₀ : Set A) := heA.isCompact_annihilator_compactOpen L₀
    (IsUltrametricDist.isOpen_closedBall _ hr₀.ne') (isCompact_closedBall _ _)
  let V' := Q ⁻¹' V
  have hV' : IsOpen V' := hV.preimage Q.continuous
  have hNil' : ∀ x ∈ projectedAnnulus p d, IsNilpotent x → x ∈ V' := by
    intro x hx hn
    have hfx : α x = x := by
      obtain ⟨y, hy⟩ := hx.2.1
      exact hy ▸ hpS y
    have hQx : (Q x).val = x := (hQ x).trans (hpId x hfx)
    apply hNil (Q x)
    · change 1 / ‖d‖ ≤ ‖(Q x).val‖
      rw [hQx]
      exact hx.2.2
    · change ‖(Q x).val‖ ≤ 1
      rw [hQx]
      exact dist_zero_right x ▸ hx.1
    · apply (IsNilpotent.map_iff (f := (adjointFixedAlgebra α).val) Subtype.val_injective).mp
      change IsNilpotent (Q x).val
      rwa [hQx]
  obtain ⟨b₀, hb₀, η, hη, hOrbit⟩ :=
    projectedOrbitNearNilpotents p d (D₀ : Set A) V' C hd hD₀ hV' hC hNil'
  let Dmax := max 1 ‖(1 : A)‖
  have hDmax : 1 ≤ Dmax := le_max_left _ _
  have hDpos : 0 < Dmax := zero_lt_one.trans_le hDmax
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  let R := min 1 (min ε₀ (min εG (min εI (min εF (min εK (η / (Dmax * c)))))))
  have hR : 0 < R := lt_min zero_lt_one (lt_min hε₀ (lt_min hεG (lt_min hεI (lt_min hεF
    (lt_min hεK (div_pos hη (mul_pos hDpos hcpos)))))))
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrBounds : r < 1 ∧ r < ε₀ ∧ r < εG ∧ r < εI ∧ r < εF ∧ r < εK ∧ r < η / (Dmax * c) := by
    simpa only [R, lt_min_iff] using (half_lt_self hR : r < R)
  obtain ⟨hr₁, hrε₀, hrεG, hrεI, hrεF, hrεK, hrη⟩ := hrBounds
  have hrK := hεKsub r hr hr₁ hrεK.le
  have hSmallR : Dmax * (c * r) < 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrε₀.le hcpos.le) hDpos.le).trans_lt
      hsmall
  have hcr : c * r < 1 :=
    (le_mul_of_one_le_left (mul_nonneg hcpos.le hr.le) hDmax).trans_lt hSmallR
  have hrD : Dmax * (c * r) < η := by
    have h := (lt_div_iff₀ (mul_pos hDpos hcpos)).mp hrη
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  let Br := normUnitCongruence (R := A) (mul_nonneg (zero_le_one.trans hc) hr.le) hcr
  let Lr := L(A, hr)
  let Dr := heA.annihilator (Lr : Set A)
  have hDr : IsCompact (Dr : Set A) := heA.isCompact_annihilator_compactOpen Lr
    (IsUltrametricDist.isOpen_closedBall _ hr.ne') (isCompact_closedBall _ _)
  obtain ⟨bA, hbA⟩ :=
    hDr.exists_bound_of_continuousOn (continuous_id : Continuous (id : A → A)).continuousOn
  obtain ⟨t₀, ht₀, ht₀₁, hMtrans⟩ := exists_normUnitCongruence_subset hTrans
  refine ⟨min dM (min εS t₀), lt_min hdM (lt_min hεS ht₀), b₀ * max 1 bA,
    mul_pos hb₀ (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro W _ _ π hπ P T hirr hU hP hT
  have hK₀ : fixedVectors π (coverNormUnit D hr₀ hr₀₁).toSubgroup ≠ ⊥ :=
    fun he => hU (eq_bot_iff.mpr ((fixedVectors_antitone π
      (show (coverNormUnit D hr₀ hr₀₁).toSubgroup ≤ U.toSubgroup from hKU)).trans_eq he))
  intro t ht ht₁ htε htK htU M hb Z B O τ hτfd hO hEval hNZ
  let : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence ht.le ht₁)
  let ι := subgroupNormSliceHom α D.base.toSubgroup ht ht₁ htK
  let hι := continuous_subgroupNormSliceHom α D.base.toSubgroup ht ht₁ htK
  obtain ⟨z, O', τ', hτfd', hO', hEval', hInt, m, _, hInter, hFix⟩ :=
    hWitness π hπ P T hirr hP hT r hr hr₁ hcr hrε₀.le t ht ht₁ (htε.trans (min_le_left _ _)) hrK htK htU τ hNZ
  let : FiniteDimensional ℂ τ' := hτfd'
  let y : G := s * D.lift (ι m)
  have hy : projection κ y = projection κ s * Units.map (S).val.toMonoidHom m.val := by
    rw [show y = s * D.lift (ι m) from rfl, map_mul, D.projects]
    rfl
  let γ := unitConjugationAlgEquiv (F := F) (projection κ y)
  obtain ⟨Y, hY, hproj⟩ := hSlice t ht ht₁ r hr hr₁
    (htε.trans ((min_le_right _ _).trans (min_le_left _ _))) hrεG.le hrK ι hι (fun _ => rfl)
    τ'.representation τ.representation τ'.isSmooth τ.isSmooth B Br Z z O O' hO hO' hEval hEval'
    hInt
  obtain ⟨X, hX, hγX⟩ := hSelf r hr hr₁ r hr hr₁ hrεI.le hrεI.le hrK hrK y γ
    (unitConjugationAlgEquiv_symm_units (projection κ y)) (heAInv (projection κ y))
    τ'.representation τ'.representation τ'.isSmooth τ'.isSmooth Br Br z z O' O' hO' hO'
    hEval' hEval' hInter
  obtain ⟨g, hJg⟩ := hFix (coverNormUnit D hr₀ hr₀₁) hK₀
  obtain ⟨x, hx, hxg⟩ := hFixed r hr hr₁ r₀ hr₀ hr₀₁ hrεF.le hr₀ε hrK hr₀K g
    (unitConjugationAlgEquiv (F := F) (projection κ g))
    (unitConjugationAlgEquiv_symm_units (projection κ g)) (heAInv (projection κ g))
    τ'.representation τ'.isSmooth Br z O' hO' hEval' hJg
  have hβ (u : A) : ‖u - p u‖ ≤ C * ‖γ u - u‖ := by
    have hm₀ : m.val ∈ normUnitCongruence (R := S) ht₀.le ht₀₁ := by
      exact (show ‖(m.val : S) - 1‖ ≤ t from m.property).trans
        (htε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hm := hMtrans hm₀ u
    change ‖u - p u‖ ≤ C * ‖fixedUnitAdjoint α m.val u - u‖ at hm
    have hγ : γ u = fixedUnitAdjoint α m.val u := by
      change unitConjugationAlgEquiv (F := F) (projection κ y) u = _
      rw [hy]
      exact unitConjugation_mul_fixedUnit α (projection κ s) (fun _ => rfl) m.val u
    rw [hγ]
    exact hm
  have hsat : unitConjugationAlgEquiv (F := F) (projection κ g) x ∈ conjugationSaturation (D₀ : Set A) :=
    mem_iUnion.mpr ⟨(projection κ g), x, hx, rfl⟩
  refine ⟨Q Y, hproj, fun hYlarge => ?_⟩
  have hA (k : Aˣ) (hk : k ∈ Br) (z : A) :
      ‖conjugationHomeomorph k z - z‖ ≤ Dmax * (c * r) * ‖z‖ :=
    normUnitConjugationDisplacement (mul_nonneg (zero_le_one.trans hc) hr.le) hcr k hk z
  obtain ⟨a, ha, hAnn, hVY⟩ := hOrbit Br Dr z γ bA (Dmax * (c * r))
    (normCongruence_preserves_dual heA heAInv hr _ hcr hSmallR)
    hbA hA hβ hrD ⟨X, hX, hγX⟩ ⟨_, hxg, hsat⟩ Y hY hYlarge
  have hLower : 1 / ‖d‖ ≤ ‖a • Q Y‖ := hAnn.2.2
  have hUpper : ‖a • Q Y‖ ≤ 1 := dist_zero_right (a • p Y) ▸ hAnn.1
  have hImg : Q (a • p Y) = a • Q Y := by
    rw [map_smul]
    exact congrArg (a • ·) (Subtype.ext (show (Q (p Y)).val = (Q Y).val from hpId (p Y) (hpS Y)))
  change Q (a • p Y) ∈ V at hVY
  rw [hImg] at hVY
  exact ⟨a, ha, hLower, hUpper, hVY⟩

end CoverSemisimpleSlice

end Langlands.KazhdanPatterson
