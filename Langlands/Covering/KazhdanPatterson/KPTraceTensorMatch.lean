import Langlands.Covering.KazhdanPatterson.KPTraceTensorCharacters
import Langlands.Covering.KazhdanPatterson.KPTraceCentralAverages
import Langlands.Covering.KazhdanPatterson.KPEllipticComparisonPair

/-! # Local measures and finite matching for adelic tensors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory GeneralLinear Filter
open scoped NNReal Classical

private theorem exists_central_rescaling {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    (m μ : Measure (Subgroup.center G)) [m.IsHaarMeasure] [μ.IsHaarMeasure] :
    ∃ a : ℝ≥0, 0 < a ∧ ∀ (ω : Subgroup.center G →* ℂˣ) (f : G → ℂ),
      centerAverage m ω ((a : ℂ) • f) = centerAverage μ ω f := by
  have hZ : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center G) := hZ.locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center G) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  refine ⟨Measure.haarScalarFactor μ m, Measure.haarScalarFactor_pos_of_isHaarMeasure μ m,fun ω f => ?_⟩
  rw [kpTrace_centerAverage_rescale, ← Measure.isMulLeftInvariant_eq_smul μ m]

theorem exists_kpTrace_scalar_rescaling {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] {r : ℕ} (hr : 0 < r)
    [T2Space (GeneralLinear r F)] [LocallyCompactSpace (GeneralLinear r F)]
    [SecondCountableTopology (GeneralLinear r F)]
    [MeasurableSpace (Subgroup.center (GeneralLinear r F))] [BorelSpace (Subgroup.center (GeneralLinear r F))]
    (m : Measure (Subgroup.center (GeneralLinear r F))) (μ : Measure Fˣ)
    [m.IsHaarMeasure] [μ.IsHaarMeasure] :
    ∃ a : ℝ≥0, 0 < a ∧ ∀ (ω : Subgroup.center (GeneralLinear r F) →* ℂˣ) (χ : Fˣ →* ℂˣ),
      (∀ z, ω (scalarCenterContinuousEquiv hr z) = χ z) → ∀ f : GeneralLinear r F → ℂ,
      centerAverage m ω ((a : ℂ) • f) = glCentralAverage μ χ f := by
  let e := scalarCenterContinuousEquiv (R := F) hr
  have := e.isHaarMeasure_map μ
  obtain ⟨a,ha,h⟩ := exists_central_rescaling m (μ.map e)
  refine ⟨a,ha,fun ω χ hω f => ?_⟩
  have he : ω = χ.comp e.symm.toMonoidHom := by
    apply MonoidHom.ext
    intro z
    exact (congrArg ω (e.apply_symm_apply z)).symm.trans (hω _)
  rw [h,he]
  exact centerAverage_scalar hr μ χ f

theorem exists_kpTrace_cover_rescaling {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center H)] [BorelSpace (Subgroup.center H)]
    (e : G ≃* H) (he : IsHomeomorph e)
    (m : Measure (Subgroup.center G)) (μ : Measure (Subgroup.center H))
    [m.IsHaarMeasure] [μ.IsHaarMeasure] :
    ∃ a : ℝ≥0, 0 < a ∧ ∀ (ω : Subgroup.center G →* ℂˣ) (χ : Subgroup.center H →* ℂˣ),
      ω.comp (Subgroup.centerCongr e.symm).toMonoidHom = χ → ∀ f : H → ℂ,
      centerAverage m ω ((a : ℂ) • (f ∘ e)) = centerAverage μ χ f ∘ e := by
  have hi : Continuous e.symm := ((Equiv.isHomeomorph_iff e.toEquiv).mp he).2
  let k : Subgroup.center H ≃ₜ* Subgroup.center G :=
    { Subgroup.centerCongr e.symm with
      continuous_toFun := (hi.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (he.continuous.comp continuous_subtype_val).subtype_mk _ }
  have := k.isHaarMeasure_map μ
  obtain ⟨a,ha,h⟩ := exists_central_rescaling m (μ.map k)
  refine ⟨a,ha,fun ω χ hω f => ?_⟩
  rw [h, ← hω]
  funext g
  refine (integral_map_equiv k.toHomeomorph.toMeasurableEquiv
    (fun z => f (e (z.val * g)) * (ω z : ℂ))).trans ?_
  apply integral_congr_ae (Eventually.of_forall fun z => ?_)
  change f (e (e.symm z.val * g)) * (ω (k z) : ℂ) = f (z.val * e g) * (ω (k z) : ℂ)
  rw [map_mul, MulEquiv.apply_symm_apply]

namespace KPTraceCoverData
set_option maxRecDepth 3000
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "D" => C.datum
local notation "B" => ((D).localCocycle (.inl v)).Extension
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v

/-- Pull a twisted local test back to the product coordinates and adjust the central measure. -/
def kpTraceFiniteCoverFactor (b : ℝ≥0) (u : (T).Extension → ℂ) : B → ℂ :=
  (b : ℂ) • (u ∘ j)

/-- The two positive multipliers depend only on the measures and coordinate maps.
They convert matching local tests into tensor factors with exactly the same averages. -/
theorem exists_kpTrace_finite_match
    [TopologicalSpace (T).Extension] [IsTopologicalGroup (T).Extension]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    [MeasurableSpace (Subgroup.center (T).Extension)] [BorelSpace (Subgroup.center (T).Extension)]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    (μ : Measure Fˣ) (ν : Measure (Subgroup.center (T).Extension))
    [m.IsHaarMeasure] [μ.IsHaarMeasure] [ν.IsHaarMeasure] :
    letI := C.topology
    letI := C.group
    ∀ [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
      [BorelSpace (Subgroup.center B)] [p.IsHaarMeasure], IsHomeomorph j →
    ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
    ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ),
    IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω →
    ∀ (ω : Fˣ →* ℂˣ) (ξ : Subgroup.center G →* ℂˣ) (η : Subgroup.center B →* ℂˣ),
    (∀ z, ω z = centralIdeleCharacter K χ (kpPlaceIdeleInclusion (.inl v) z)) →
    (∀ z, ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) z) = ω z) →
    η.comp (Subgroup.centerCongr (j).symm).toMonoidHom = Ωᵥ Ω →
    ∀ (f : G → ℂ) (u : (T).Extension → ℂ),
    AreKPCentralAverageMatching (kpFinitePlace_natCast_ne_zero v) κ H c εᵥ μ ν ω f u →
    let g := centerAverage m ξ ((a : ℂ) • f)
    let t := centerAverage p η (C.kpTraceFiniteCoverFactor v b u)
    g = glCentralAverage μ ω f ∧ t = centerAverage ν (Ωᵥ Ω) u ∘ j ∧ kpTraceFiniteMatch C v g t := by
  let := C.topology
  let := C.group
  intro _ _ _ _ _ hj
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (r+1)
  obtain ⟨a,ha,hl⟩ := exists_kpTrace_scalar_rescaling (Nat.succ_pos r) m μ
  obtain ⟨b,hb,hc⟩ := exists_kpTrace_cover_rescaling j hj p ν
  refine ⟨a,b,ha,hb,fun χ Ω h ω ξ η hω hξ hη f u hm => ?_⟩
  refine ⟨hl ξ ω hξ f,hc η _ hη u,?_⟩
  rw [kpTraceFiniteCoverFactor,hl ξ ω hξ f,hc η _ hη u]
  exact kpTraceFiniteMatch.of_centralAverage C v hm
    (h.finite_coefficient hζ c C.hc C.ρ C.hJ C.s C.hs v C.ε.property)
    (fun z hz => (h.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v z hz).trans (hω z).symm)

end KPTraceCoverData
end Langlands.KazhdanPatterson
