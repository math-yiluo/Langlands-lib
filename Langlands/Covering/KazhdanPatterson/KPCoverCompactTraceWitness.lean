import Langlands.Covering.KazhdanPatterson.KPCoverCompactPushforward
import Langlands.Covering.KazhdanPatterson.KPCoverNormOrbitMatching

/-! # Compact trace witnesses on lifted congruence levels -/

noncomputable section

namespace Langlands.KazhdanPatterson

universe u v uW

open BaseChange MeasureTheory Measure HarmonicAnalysis UnitConjugation Character Set Function
  Metric _root_.Topology
open NormalizedTwoCocycle.Extension (projection)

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

/-- A nonzero compact trace on the slice forces an ambient compact type with
three intertwining properties and a frequency orbit expansion. -/
def HasCompactTraceWitness [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (S)ˣ]
    [BorelSpace (S)ˣ] (ρ : Measure S) [ρ.IsAddHaarMeasure]
    {e : R → R → ℂ} (he : IsSelfDualBicharacter e) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  ∀ [SecondCountableTopology G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W) (hπ : IsAdmissible π)
    (P : SchwartzBruhat (G × B.domain) →ₗ[ℂ] SchwartzBruhat G) (T : Distribution B.domain),
  ExponentialProductStraighteningStatement F R →
  (∀ k : Rˣ, ∀ x z, e (conjugationHomeomorph k x) (conjugationHomeomorph k z) = e x z) →
  π.IsIrreducible →
  SchwartzBruhat.IsTestPushforward (ν.prod (ρ.comap (Subtype.val : B.domain → S))) ν
    B.conjugation P →
  (Character.distribution ν π hπ).comp P = Distribution.tensor (Distribution.ofMeasure ν) T →
  ∃ (c : ℝ) (hc : 1 ≤ c), ∃ ε > (0 : ℝ), ∃ d > (0 : ℝ), max 1 ‖(1 : R)‖ * (c * ε) < 1 ∧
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
theorem compactTraceWitness [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (S)ˣ]
    [BorelSpace (S)ˣ] (ρ : Measure S) [ρ.IsAddHaarMeasure]
    {e : R → R → ℂ} (he : IsSelfDualBicharacter e) :
    HasCompactTraceWitness.{u, v, uW} B ρ he := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  intro _ _ _ _ _ ν _ _ W _ _ π hπ P T hStraighten hInv hirr hP hT
  let Δ := Character.distribution ν π hπ
  obtain ⟨c, hc, ε, hε, hsmall, hSmooth⟩ :=
    coverNormTraceSmoothing (F := F) D he (Measure.addHaar : Measure R) ν hStraighten hInv
  obtain ⟨d, hd, hHaar⟩ := exponentialCongruenceHaar (F := F) (A := S)
  refine ⟨c, hc, ε, hε, d, hd, hsmall,
    fun r hr hr₁ hcr hrε t ht ht₁ htd hrK htK htU => ?_⟩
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

end Langlands.KazhdanPatterson
