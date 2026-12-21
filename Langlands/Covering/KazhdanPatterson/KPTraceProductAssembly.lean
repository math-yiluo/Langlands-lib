import Langlands.Covering.KazhdanPatterson.KPTraceProductCompression
import Langlands.Covering.KazhdanPatterson.KPTraceUniformAssembly
import Langlands.Covering.KazhdanPatterson.KPTraceProductWeights

/-! # Uniform assembly on a finite set for the odd power comparisons -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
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
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
open BaseChange JacquetLanglands KPArchRadial Correspondence
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
open scoped KPTracePlace Matrix.Norms.Operator
local notation "∞K" => NumberField.InfinitePlace K
local notation "G" => GeneralLinear (r+1) ℂ
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
local notation "ξ" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
local notation "η" => kpTraceCoverRestriction D
variable (S₀ : Finset (Global.FinitePlace K)) (d : ∀ v : S₀, C.Component v.val)
local notation "i" => fun v : S₀ => (Sum.inl v.val : V)
local notation "A" => fun v : S₀ => C.tracePlace (d v)
open ArchimedeanGL

/-- The same finite scalings work at all odd indices. The outside levels,
central characters and archimedean factors are fixed before varying the tests. -/
def ProductAssembly [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ₀ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    (Q : S₀ → Prop) (y : ∀ v : S₀, (A v).Test) (k : S₀) (a e : S₀ → ℝ≥0)
    (g : ℕ → SmoothCompactKernel K (r+1)) (U : ℕ → ∀ w : V, B w → ℂ) : Prop :=
  letI := C.topology
  ∀ x, KPTracePlace.ProductTests (fun v => A v) Q y k x → ∀ j : ℕ,
    ∃ (F : ∀ w : V, (L) w → ℂ) (T : ∀ w : V, B w → ℂ),
      (∀ v : S₀, F (i v) = C.selectedLinear (d v) (a v) (x v)) ∧
      (∀ v : S₀, T (i v) = C.selectedCover (d v) (e v) (x v)) ∧
      (∀ z, (g (2*j+1)).val.val z = ∏ w : ∞K,
        F (.inr w) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) z)) ∧
      (∀ w : ∞K, T (.inr w) = U (2*j+1) (.inr w)) ∧
      kpTraceTensorFactors D C.ε.val F T ∧
      C.MatchedTensor m p ξ₀ η₀ (S₀.disjSum Finset.univ) F T ∧
      ∀ [∀ w : V, MeasurableSpace (B w)] [∀ w : V, BorelSpace (B w)]
        (μᵥ : ∀ w : V, Measure (B w)) [∀ w, (μᵥ w).IsHaarMeasure],
        C.AuxiliaryConditions S₀ μᵥ m p ξ₀ η₀ F T

theorem productAssembly [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
    [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    (h : C.RealizesRestrictedTensor α ν ρ m p b t χ Ω ψ)
    (hsplit : ∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1)
    {S : CuspidalOperatorRealization K r} (hχ : S.HasCentralCharacter χ) (hΩ : C.OutsideCentre Ω S₀)
    (hn : ∀ v ∉ S₀, HeightOneSpectrum.adicAbv K v (n : K) = 1)
    (hs : ∀ v ∉ S₀, ∃ φ : S.realization.Space, φ ≠ 0 ∧
      ∀ z ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.realization.localRepresentation v z φ = φ)
    (q : Bool → ↥S₀) (hq : Function.Injective q) (y : ∀ v : S₀, (A v).Test)
    (hy : ∀ j, (A (q j)).IntegralPair (y (q j))) :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    ∃ (a e : S₀ → ℝ≥0) (β : ∞K → ℝ≥0), (∀ v, 0 < a v) ∧ (∀ v, 0 < e v) ∧ (∀ w, 0 < β w) ∧
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] (R : ∞K → ℝ)
      (g : ℕ → SmoothCompactKernel K (r+1)), (∀ j z, (g j).val.val z = archLinearPower μ n R j z) →
    ∀ k : S₀, C.ProductAssembly S₀ d m p ((ξ) χ) (η Ω) (Set.range q) y k a e g
      (C.radialCoverFamily μ R β) := by
  let := C.topology
  let := C.group
  intro _ _
  obtain ⟨a,e,β,ha,he,hβ,hu⟩ := C.uniformAssembly S₀ d h hsplit hχ hΩ hn hs (Set.range q) y
    (by rintro _ ⟨j,rfl⟩; exact hy j) (q false) (q true) (hq.ne (by decide)) ⟨_,rfl⟩ ⟨_,rfl⟩
  refine ⟨a,e,β,ha,he,hβ,?_⟩
  intro _ _ μ _ R g hg k x hx j
  obtain ⟨F,U,hp,hF,hU,ht,hm,haux⟩ := hu x hx.1 hx.2.1 k hx.2.2.2.1
    (fun z hz => (hx.2.2.2.2 z hz).2) μ R (2*j)
  refine ⟨F,C.archScale β U,hF,hU,fun z => (hg _ z).trans (hp.linearTensor z).symm,?_,ht,hm,haux⟩
  intro w
  simp only [archScale,radialCoverFamily,hp.2 w]

#check ProductAssembly
end KPTraceCoverData
end Langlands.KazhdanPatterson
