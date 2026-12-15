import Langlands.Covering.KazhdanPatterson.KPTraceTensorMatching
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTopology

/-! # Simultaneous adelic realization of compatible central averages -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "P" => fun w => projection ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 3500
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "e" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "χₗ" => restriction (MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv Q)) (linear_centre Q) e
local notation "ηₗ" => restriction (D).coverMap (D).coverMap_mem_center_iff d
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

/-- The descended character, finite restrictions and factorization on every
restricted tensor with fixed measures and normalization constants. -/
def RealizesTensor [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (α : Measure ℝ≥0ˣ) (ν : Measure (Subgroup.center H)) (ρ : Measure (Subgroup.center M))
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (b t : ℂ) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ) (ψ : Subgroup.center M →* ℂˣ)
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w : V, Subgroup.center (B w) →* ℂˣ) : Prop :=
  letI := C.topology
  letI := C.group
  letI := (D).adelicTopology
  Compat χ Ω ∧ Continuous ψ ∧ (∀ z, ψ (kpTraceCentreSnd d z) = Ω z) ∧
  (∀ (v : HeightOneSpectrum (𝓞 K)) z, ξ (.inl v) (scalarCenterContinuousEquiv (Nat.succ_pos r) z) =
    centralIdeleCharacter K χ (kpPlaceIdeleInclusion (.inl v) z)) ∧
  (∀ v, (η (.inl v)).comp (Subgroup.centerCongr (j v).symm).toMonoidHom = Ωᵥ v Ω) ∧
  ∀ (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ), kpTraceTensorFactors D C.ε.val f u →
    let F := kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b f
    let U := kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) α t u
    Continuous F ∧ HasCompactSupport F ∧ Continuous U ∧ HasCompactSupport U ∧
    kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε U ∧
    kpTraceFactoredPair D (Nat.succ_ne_zero r) C.ε.val (fun w => centerAverage (m w) (ξ w) (f w))
      (fun w => centerAverage (p w) (η w) (u w)) (centerAverage ν ((ω) χ) F) (centerAverage ρ ψ U)

/-- The same measures and normalizations work for every compatible pair with
linear character trivial on the positive split factor. -/
theorem exists_realizesTensor [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [BorelSpace (Subgroup.center H)] [∀ w : V, BorelSpace (Subgroup.center ((L) w))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] [α.IsMulRightInvariant]
    (ν : Measure (Subgroup.center H)) [ν.IsHaarMeasure] (ρ : Measure (Subgroup.center M)) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ [BorelSpace (Subgroup.center M)] [ρ.IsHaarMeasure] [∀ w : V, BorelSpace (Subgroup.center (B w))],
    ∃ (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
      (b t : ℂ), (∀ w, (m w).IsHaarMeasure) ∧ (∀ w, (p w).IsHaarMeasure) ∧ b ≠ 0 ∧ t ≠ 0 ∧
      ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ), Compat χ Ω →
        (∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1) →
        ∃ ψ ξ η, C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro _ _ _
  obtain ⟨hl,hl',hl'',hb,hb',hb'',hg,hg',hg'',hh,he,he',he'',hq,hq',hq''⟩ :=
    C.tensorTopology (Nat.succ_ne_zero r)
  obtain ⟨m,p,b,t,hm,hp,hb₀,ht₀,h⟩ := exists_kpTraceAdelicTensor D C.levels C.proj
    (Nat.succ_ne_zero r) (fun a => Subtype.ext a.property) α ν ρ
  refine ⟨m,p,b,t,hm,hp,hb₀,ht₀,?_⟩
  intro χ Ω hc hχ
  obtain ⟨ψ,hψ,hΩ,hε,hη⟩ := C.exists_kpTrace_quotient_character χ Ω hc
  refine ⟨ψ,χₗ ((ω) χ),ηₗ ψ,hc,hψ,hΩ,?_,hη,?_⟩
  · intro v z
    exact kpTrace_linear_restriction n (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom hχ _ z
  · rintro f u ⟨hf,hfc,ht,hu,huc,huk,hs⟩
    exact h ((ω) χ) ψ C.ε (kpTraceLinearCharacter_continuous (Nat.succ_pos r)
      (centralIdeleCharacter K χ).continuous) hψ hε f u hf hfc ht hu huc huk hs

end KPTraceCoverData
end Langlands.KazhdanPatterson
