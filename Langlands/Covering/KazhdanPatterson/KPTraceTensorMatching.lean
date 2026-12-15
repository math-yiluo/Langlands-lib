import Langlands.Covering.KazhdanPatterson.KPTraceTensorAssembly
import Langlands.Covering.KazhdanPatterson.KPTraceScaledUnitMatch
import Langlands.Covering.KazhdanPatterson.KPTraceMatchedTests

/-! # Matching central averages of restricted tensors -/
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

/-- The levels outside `S` are tame, both central restrictions are unramified there,
and the test factors are the units scaled for the given central measures. -/
def TameOutside [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    (S : Finset V) (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  ∀ w ∉ S, w ∈ kpNumberFieldTamePlaces (K := K) n ∧
    (∀ z : Subgroup.center ((L) w), z.val ∈ (I) w → ξ w z = 1) ∧
    (∀ z : Subgroup.center (B w), z.val ∈ (D).liftedLevel w → η w z = 1) ∧
    f w = (kpTraceUnitScale (m w) ((I) w) : ℂ) • kpTraceLinearTailUnit w ∧
    u w = (kpTraceUnitScale (p w) (((I) w).comap (P w)) : ℂ) • kpTraceTailUnit D C.ε.val w

theorem TameOutside.assemble [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {S : Finset V} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (ht : C.TameOutside m p ξ η S f u) (h : C.TensorAverages m p ξ η)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    (hs : ∀ w ∈ S, C.LocalTest w (f w) (u w)) :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    kpTraceTensorFactors D C.ε.val f u := by
  let := C.topology
  let := C.group
  intro _ _
  exact h.assemble C S f u hs fun w hw => ⟨(ht w hw).1,(ht w hw).2.2.2⟩

/-- The local transfer of the unit supplies all the missing finite matches. -/
theorem TameOutside.matched [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {S : Finset V} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (ht : C.TameOutside m p ξ η S f u) (hu : C.kpTraceTameUnitTransfer)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure] :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ),
    IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω →
    (∀ (v : HeightOneSpectrum (𝓞 K)) z, ξ (.inl v) (scalarCenterContinuousEquiv (Nat.succ_pos r) z) =
      centralIdeleCharacter K χ (kpPlaceIdeleInclusion (.inl v) z)) →
    (∀ v, (η (.inl v)).comp (Subgroup.centerCongr (j v).symm).toMonoidHom = Ωᵥ v Ω) →
    let a := fun w => centerAverage (m w) (ξ w) (f w)
    let b := fun w => centerAverage (p w) (η w) (u w)
    ∀ {F U}, kpTraceFactoredPair D (Nat.succ_ne_zero r) C.ε.val a b F U →
      (∀ v, Sum.inl v ∈ S → kpTraceFiniteMatch C v (a (.inl v)) (b (.inl v))) →
      kpTraceInfiniteMatch C a b →
      (∃ v : HeightOneSpectrum (𝓞 K), kpTraceExceptionalZero
        (F := (NumberField.HeightOneSpectrum.adicAbv K v).Completion) K n (a (.inl v))) →
      kpTraceMatchedTests C (Nat.succ_ne_zero r) F U := by
  let := C.topology
  let := C.group
  intro _ _ χ Ω hc hξ hη a b F U hpair hfin hinf hzero
  refine ⟨a,b,hpair,?_,hinf,hzero⟩
  intro v
  by_cases hv : Sum.inl v ∈ S
  · exact hfin v hv
  obtain ⟨hw,hl,hb,hf,hg⟩ := ht _ hv
  obtain ⟨ht₂,hlc,hsc⟩ := kpTrace_place_topology K (r+1) (.inl v)
  obtain ⟨ht₂',hlc',hsc'⟩ := kpTrace_local_cover_topology ((D).localCocycle (.inl v)) (C.proj _)
  dsimp only [a,b]
  rw [hf,hg]
  exact (@scaledUnitMatch K _ _ n r _ hζ c C v hu hw
    (inferInstanceAs (MeasurableSpace (Subgroup.center ((L) (.inl v)))))
    (inferInstanceAs (BorelSpace (Subgroup.center ((L) (.inl v))))) _
    (m (.inl v)) (p (.inl v)) (inferInstanceAs (m (.inl v)).IsHaarMeasure)
    ht₂' hlc' hsc' _ _ χ Ω hc
    (ξ (.inl v)) (η (.inl v)) (hξ v) (hη v) hl hb).2.2.2.2

end KPTraceCoverData
end Langlands.KazhdanPatterson
