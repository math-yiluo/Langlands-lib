import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerFactors
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticPair
import Langlands.Covering.KazhdanPatterson.KPCuspidalFixedNormTraceStatement

/-! # Traces of matching factors at a finite place -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option Elab.async false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl projection)
open JacquetLanglands BaseChange KTheory Global
open scoped NNReal Classical

namespace KPTraceCoverData
set_option maxRecDepth 7000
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
local notation "W" => (T).Extension
local notation "w" => (Sum.inl v : KTheory.NumberFieldPlace K)
open kpTraceCentreCoordinates
open TraceFormula AdelicBlockDeterminantCharacter
local notation "ξ" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r)
  (kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom) w
local notation "η" => fun Ω => kpTraceCoverRestriction D Ω w
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i

variable [Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)]
  [MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion))]
  [MeasurableSpace (Subgroup.center (C.datum.localCocycle (.inl v)).Extension)]
  (m : Measure (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion)))
  (p : Measure (Subgroup.center (C.datum.localCocycle (.inl v)).Extension))
  (S : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)))

/-- On compact factors record the two local traces relative to the original
covered test. On their averages record matching and elliptic support. -/
def HasPowerTraceFactors :
    letI := S.topology
    haveI := S.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := S.t2Space
    haveI := S.locallyCompactSpace
    haveI := S.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace W := borel _
    haveI : BorelSpace W := ⟨rfl⟩
    ∀ (μ : Measure G) (ν : Measure W) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
      (_ _ : ℂ) (_ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (_ : Z →* ℂˣ), Prop := by
  let := S.topology
  have := S.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := S.t2Space
  have := S.locallyCompactSpace
  have := S.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace W := borel _
  have : BorelSpace W := ⟨rfl⟩
  intro μ ν _ _ a b χ Ω
  exact ∀ u : SchwartzBruhat W, Function.support u ⊆ kpRegularPowerLocus T →
    ∃ (l : SchwartzBruhat G) (y : SchwartzBruhat W),
    let z := (y : W → ℂ) ∘ j
    let f := centerAverage m ((ξ) χ) l
    let g := centerAverage p ((η) Ω) z
    C.LocalTest w l z ∧ IsLocallyConstant l ∧ IsLocallyConstant z ∧
    IsKPPowerMatch hn κ H c f (g ∘ C.traceLocalEquiv v) ∧
    (Function.support u ⊆ kpEllipticPowerLocus T →
      IsEllipticSupported f ∧ ∀ x, g x ≠ 0 → IsRegularElliptic x.right) ∧
    (∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ W V) (hρ : IsAdmissible ρ),
      (∀ t x, ρ (inl T t) x = ((εᵥ).val t : ℂ) • x) →
      Character.distribution ν ρ hρ y = b * Character.distribution ν ρ hρ u) ∧
    ∀ {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
      (ρ : Representation ℂ W V) (π : Representation ℂ G U) (hρ : IsAdmissible ρ) (hπ : IsAdmissible π),
      IsKPCharacterLift hn κ H c S εᵥ ρ π →
      Character.distribution μ π hπ l = a * Character.distribution ν ρ hρ u

/-- The trace multipliers are nonzero and simultaneous for arbitrary fixed
local Haar measures, all compatible characters and all regular power tests. -/
theorem exists_powerTraceFactors [BorelSpace (Subgroup.center G)] [BorelSpace (Subgroup.center B)]
    [m.IsHaarMeasure] [p.IsHaarMeasure] :
    letI := S.topology
    haveI := S.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := S.t2Space
    haveI := S.locallyCompactSpace
    haveI := S.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace W := borel _
    haveI : BorelSpace W := ⟨rfl⟩
    ∀ (μ : Measure G) (ν : Measure W) [μ.IsHaarMeasure] [ν.IsHaarMeasure],
      ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ), Compat χ Ω →
      (∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1) →
      C.HasPowerTraceFactors v m p S μ ν a b χ Ω := by
  let := S.topology
  have := S.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := S.t2Space
  have := S.locallyCompactSpace
  have := S.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace W := borel _
  have : BorelSpace W := ⟨rfl⟩
  intro μ ν _ _
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (r+1)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨a,b,ha,hb,hpair⟩ := C.exists_powerFactors v m p S rfl
  obtain ⟨μ₀,hμ₀,htr⟩ := kpTrace_of_characterLift hn κ H c εᵥ S ν
  let s := Measure.haarScalarFactor μ₀ μ
  have hs : 0 < s := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  let α := kpTraceTransferFactor F (r+1) n c * (s : ℂ)
  have hα : α ≠ 0 := mul_ne_zero (kpTraceTransferFactor_ne_zero _ _) (by exact_mod_cast hs.ne')
  refine ⟨(a : ℂ) / α, (b : ℂ), div_ne_zero (by exact_mod_cast ha.ne') hα,
    by exact_mod_cast hb.ne', ?_⟩
  intro χ Ω h hχ u hu
  obtain ⟨f,hf,ht,hl,hy,hm,he⟩ := hpair χ Ω h hχ u hu
  refine ⟨(a : ℂ) • f, (b : ℂ) • kpTraceProjectedFactor (inl T) (εᵥ).val u,
    ht,hl,hy,hm,he,?_,?_⟩
  · intro V _ _ ρ hρ hg
    rw [map_smul, smul_eq_mul, kpTraceProjectedFactor,
      distribution_antiGenuineProjection ν ρ hρ _ _ hg]
  · intro V U _ _ _ _ ρ π hρ hπ hρπ
    have hscale : Character.distribution μ₀ π hπ f = (s : ℂ) * Character.distribution μ π hπ f := by
      simpa only [s, ← Measure.isMulLeftInvariant_eq_smul μ₀ μ] using distribution_smul_measure μ π hπ s f
    have hval : Character.distribution ν ρ hρ u = α * Character.distribution μ π hπ f := by
      rw [htr ρ π hρ hπ hρπ u (fun _ hx => hu hx) f hf,hscale]
      exact (mul_assoc _ _ _).symm
    rw [map_smul,smul_eq_mul,hval,← mul_assoc,div_mul_cancel₀ _ hα]

end KPTraceCoverData
end Langlands.KazhdanPatterson
