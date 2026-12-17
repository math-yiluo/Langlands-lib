import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.Covering.KazhdanPatterson.KPTraceAuxiliaryAssembly
import Langlands.Covering.KazhdanPatterson.KPTraceOutsideCentre
import Langlands.Covering.KazhdanPatterson.KPTraceArchMatchedFactors
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedTensor

/-! # Uniform choices for a family of auxiliary tensors -/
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

/-- Fix integral pairs at the places satisfying `Q` and allow every matching
pair elsewhere. All scales can be chosen before varying either the finite
tests or the radial powers. -/
def UniformAssemblyStatement : Prop :=
  ∀ [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
    [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure],
    C.RealizesRestrictedTensor α ν ρ m p b t χ Ω ψ →
    (∀ a : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K a) = 1) →
    ∀ {S : CuspidalOperatorRealization K r}, S.HasCentralCharacter χ → C.OutsideCentre Ω S₀ →
    (∀ v ∉ S₀, HeightOneSpectrum.adicAbv K v (n : K) = 1) →
    (∀ v ∉ S₀, ∃ φ : S.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.realization.localRepresentation v k φ = φ) →
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure]
      (Q : S₀ → Prop) (y : ∀ v : S₀, (A v).Test), (∀ v, Q v → (A v).IntegralPair (y v)) →
    ∀ v₀ v₁ : S₀, v₁ ≠ v₀ → Q v₀ → Q v₁ →
    ∃ (a e : S₀ → ℝ≥0) (β : ∞K → ℝ≥0), (∀ v, 0 < a v) ∧ (∀ v, 0 < e v) ∧ (∀ w, 0 < β w) ∧
    ∀ (x : ∀ v : S₀, (A v).Test), (∀ v, Q v → x v = y v) → (∀ v, ¬Q v → (A v).Matches (x v)) →
    ∀ k : S₀, (∀ g, (x k).1 g ≠ 0 → IsRegularSemisimple (g ^ n)) →
    (∀ z, (x k).2 z ≠ 0 → IsRegularSemisimple (projection (A k).G z)) →
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] (R : ∞K → ℝ) (l : ℕ),
    ∃ (F : ∀ w : V, (L) w → ℂ) (U : ∀ w : V, B w → ℂ),
      HasArchPowerFactors C μ R (l+1) F U ∧
      (∀ v : S₀, F (i v) = C.selectedLinear (d v) (a v) (x v)) ∧
      (∀ v : S₀, U (i v) = C.selectedCover (d v) (e v) (x v)) ∧
      let T := C.archScale β U
      kpTraceTensorFactors D C.ε.val F T ∧
      C.MatchedTensor m p ((ξ) χ) (η Ω) (S₀.disjSum Finset.univ) F T ∧
      ∀ [∀ w : V, MeasurableSpace (B w)] [∀ w : V, BorelSpace (B w)]
        (μᵥ : ∀ w : V, Measure (B w)) [∀ w, (μᵥ w).IsHaarMeasure],
        C.AuxiliaryConditions S₀ μᵥ m p ((ξ) χ) (η Ω) F T

theorem uniformAssembly : C.UniformAssemblyStatement S₀ d := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro _ _ _ _ ms ps α ν ρ m p b t χ Ω ψ _ _ h hsplit S hχ hΩ hn hs _ _ Q y hy v₀ v₁ hv h₀ h₁
  unfold RealizesRestrictedTensor at h
  have choosePair (v : S₀) : ∃ a e : ℝ≥0, 0 < a ∧ 0 < e ∧ ∀ x : (A v).Test,
      (Q v → x = y v) → (¬Q v → (A v).Matches x) →
      @ScaledPair K _ _ n r _ hζ c C v.val (d v) (ms (i v)) (ps (i v))
        (m (i v)) (p (i v)) ((ξ) χ (i v)) (η Ω (i v)) a e (Q v) x := by
    obtain ⟨hfree,hfixed⟩ := C.realizedScales (d v) h
    by_cases hv' : Q v
    · obtain ⟨a,e,he⟩ := hfixed (y v) (hy v hv')
      refine ⟨a,e,he.1,he.2.1,fun x hx _ => ?_⟩
      rw [hx hv',eq_true hv']
      exact he
    obtain ⟨a,e,ha,he,hmatch⟩ := hfree
    refine ⟨a,e,ha,he,fun x _ hx => ?_⟩
    rw [eq_false hv']
    exact hmatch x (hx hv')
  choose a e ha he hpairs using choosePair
  obtain ⟨β,hβ,harch⟩ := C.archMatchedFactors m p
  refine ⟨a,e,β,ha,he,hβ,?_⟩
  intro x hx hx' k hk hk' _ _ μ _ R l
  obtain ⟨f,u,hu,hf₀,hu₀⟩ := HasArchPowerFactors.extend C μ R (l+1)
    (fun v => (kpTraceUnitScale (m (.inl v)) ((I) (.inl v)) : ℂ) • kpTraceLinearTailUnit (.inl v))
    (fun v => (kpTraceUnitScale (p (.inl v)) (((I) (.inl v)).comap (P (.inl v))) : ℂ) •
      kpTraceTailUnit D C.ε.val (.inl v))
  obtain ⟨hi,hm,hl,_,hc⟩ := harch χ Ω h.1 hsplit μ R l f u hu
  have ht := h.tameOutside C hχ hΩ hn hs (f := f) (u := C.archScale β u)
    (fun v _ => hf₀ v) (fun v _ => hu₀ v)
  let F := replaceFinite (Y := fun w => (L) w → ℂ) f (fun v : S₀ => C.selectedLinear (d v) (a v) (x v))
  let U := replaceFinite (Y := fun w => B w → ℂ) u (fun v : S₀ => C.selectedCover (d v) (e v) (x v))
  have hcomm : replaceFinite (Y := fun w => B w → ℂ) (C.archScale β u)
      (fun v : S₀ => C.selectedCover (d v) (e v) (x v)) = C.archScale β U := by
    funext w
    cases w <;> rfl
  have hpair := fun v => hpairs v (x v) (hx v) (hx' v)
  have hI : (A v₀).IntegralPair (x v₀) := hx v₀ h₀ ▸ hy v₀ h₀
  have aux [∀ w : V, MeasurableSpace (B w)] [∀ w : V, BorelSpace (B w)]
      (μᵥ : ∀ w : V, Measure (B w)) [∀ w, (μᵥ w).IsHaarMeasure] :
      C.MatchedTensor m p ((ξ) χ) (η Ω) (S₀.disjSum Finset.univ) F (C.archScale β U) ∧
      C.AuxiliaryConditions S₀ μᵥ m p ((ξ) χ) (η Ω) F (C.archScale β U) := by
    rw [← hcomm]
    exact C.auxiliaryAssembly S₀ d ht hi hm hl (hc μᵥ) v₀ v₁ k a e Q x hv h₁ hI hk hk' hpair
  have hmatch : C.MatchedTensor m p ((ξ) χ) (η Ω) (S₀.disjSum Finset.univ) F (C.archScale β U) := by
    let : ∀ w : V, MeasurableSpace (B w) := fun w => borel _
    have : ∀ w : V, BorelSpace (B w) := fun w => ⟨rfl⟩
    obtain ⟨_,_,_,hT,hsc,hlc,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
    exact (aux (fun w => (Measure.haar : Measure (B w)))).1
  refine ⟨F,U,⟨hu.1,hu.2⟩,?_,?_,hmatch.1.assemble C (h.averages C) hmatch.2.1,hmatch,
    by intro _ _ μᵥ _; exact (aux μᵥ).2⟩
  · intro v
    exact replaceFinite_of_mem (Y := fun w => (L) w → ℂ) f
      (fun w : S₀ => C.selectedLinear (d w) (a w) (x w)) v.val v.property
  · intro v
    exact replaceFinite_of_mem (Y := fun w => B w → ℂ) u
      (fun w : S₀ => C.selectedCover (d w) (e w) (x w)) v.val v.property

end KPTraceCoverData
end Langlands.KazhdanPatterson
