import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerTensor
import Langlands.Covering.KazhdanPatterson.KPTraceLinearRegularity

/-! # Power transfer retaining supercusp conditions at a finite place -/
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

/-- Vanishing of all two-sided constant terms of the ordinary star pullback. -/
def CuspidalStarPullback (u : W → ℂ) : Prop :=
  letI : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  kpTraceLinearSupercusp («F» := F) (kpStarPullback hn κ H c εᵥ u)

/-- The adelic local factor is the transport of a supercusp form in the
specified twisted coordinates. -/
def HasCoverCuspFactor (S : LocalSplitData (projection T)) (y : B → ℂ) : Prop :=
  letI := S.topology
  letI : MeasurableSpace W := borel _
  ∃ a : W → ℂ, y = a ∘ j ∧ IsCoverSupercuspForm T a

variable
  [MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion))]
  [MeasurableSpace (Subgroup.center (C.datum.localCocycle (.inl v)).Extension)]
  (m : Measure (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion)))
  (p : Measure (Subgroup.center (C.datum.localCocycle (.inl v)).Extension))
  (S : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)))

/-- Choose the ordinary Haar measure for the character identity. The
ordinary and covered supercusp conditions are preserved independently, so
they can be imposed at different places in a tensor. -/
theorem exists_cuspPowerFactors [BorelSpace (Subgroup.center G)] [BorelSpace (Subgroup.center B)]
    [m.IsHaarMeasure] [p.IsHaarMeasure] :
    letI := S.topology
    letI : MeasurableSpace G := borel _
    letI : MeasurableSpace W := borel _
    ∀ (ν : Measure W) [ν.IsHaarMeasure],
      ∃ (μ : Measure G) (hμ : μ.IsHaarMeasure) (a b : ℂ),
      letI := hμ
      a ≠ 0 ∧ b ≠ 0 ∧
      ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ), Compat χ Ω →
      (∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1) →
      ∀ u : SchwartzBruhat W, Function.support u ⊆ kpRegularPowerLocus T →
        ∃ (l : G → ℂ) (y : B → ℂ),
        let f := centerAverage m ((ξ) χ) l
        let g := centerAverage p ((η) Ω) y
        (C.LocalTest w l y ∧ IsLocallyConstant l ∧ IsLocallyConstant y ∧
          IsKPPowerMatch hn κ H c f (g ∘ C.traceLocalEquiv v)) ∧
        (Function.support u ⊆ kpEllipticPowerLocus T →
          IsEllipticSupported f ∧ ∀ x, g x ≠ 0 → IsRegularElliptic x.right) ∧
        (C.CuspidalStarPullback v u → kpTraceLinearSupercusp («F» := F) l) ∧
        (IsCoverSupercuspForm T u → C.HasCoverCuspFactor v S y) ∧
        C.RealizesPowerTraces v S l y μ ν a b u := by
  let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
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
  intro ν _
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨a,b,ha,hb,hpair⟩ := C.exists_powerFactors v m p S rfl
  obtain ⟨μ,hμ,htr⟩ := kpTrace_of_characterLift hn κ H c εᵥ S ν
  let α := kpTraceTransferFactor F (r+1) n c
  have hα : α ≠ 0 := kpTraceTransferFactor_ne_zero _ _
  refine ⟨μ,hμ,(a : ℂ) / α,(b : ℂ),div_ne_zero (by exact_mod_cast ha.ne') hα,
    by exact_mod_cast hb.ne',?_⟩
  intro χ Ω h hχ u hu
  obtain ⟨f,hf,ht,hl,hy,hm,he⟩ := hpair χ Ω h hχ u hu
  let y := kpTraceProjectedFactor (inl T) (εᵥ).val u
  refine ⟨(a : ℂ) • (f : G → ℂ), C.kpTraceSelectedFactor v b u,⟨ht,hl,hy,hm⟩,he,?_,?_,
    (a : ℂ) • f,(b : ℂ) • y,rfl,rfl,?_,?_⟩
  · intro hc
    have hc' : IsGLSupercuspForm (f : G → ℂ) := by
      rw [show (f : G → ℂ) = _ from funext hf]
      exact hc
    intro I hI vol hvol x z
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hc' I hI vol hvol, mul_zero]
  · intro hc
    have hc' : IsCoverSupercuspForm T y := kpTraceProjectedFactor_supercusp T S hn rfl (εᵥ).val u hc
    refine ⟨(b : ℂ) • (y : W → ℂ),rfl,?_⟩
    intro I hI N hm hi vol hvol x z
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hc' I hI N hm hi vol hvol, mul_zero]
  · intro V _ _ ρ hρ hg
    rw [map_smul,smul_eq_mul]
    unfold y kpTraceProjectedFactor
    rw [distribution_antiGenuineProjection ν ρ hρ _ _ hg]
  · intro V U _ _ _ _ ρ π hρ hπ hρπ
    have ht' : Character.distribution ν ρ hρ u = α * Character.distribution μ π hπ f :=
      htr ρ π hρ hπ hρπ u (fun _ hx => hu hx) f hf
    rw [map_smul,smul_eq_mul,ht',← mul_assoc,div_mul_cancel₀ _ hα]

end KPTraceCoverData
end Langlands.KazhdanPatterson
