import Langlands.Covering.KazhdanPatterson.KPLeviUniformLevels
import Langlands.Covering.KazhdanPatterson.KPLeviInducedParameter

/-! # Spherical models at common good places of all Levi summands -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 24000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear Langlands.Analysis Langlands.UnitaryOccurrence Filter
open Global KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open Covering.GenuineAutomorphic _root_.MeasureTheory
open GeneralLinear.Iwasawa (IsUniformizingElement)
open scoped Classical
open private singleton_scalar from Langlands.Covering.KazhdanPatterson.KPLeviSummandScalars
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)
  (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
  {E M : Type} [Group M] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem uncorrected_scalar [CompleteSpace E] [Nontrivial E] {ρ : Representation ℂ M E}
    {j : C.datum.cocycle.Extension →* M} (hn : ∀ m x, ‖ρ m x‖ = ‖x‖)
    (hi : IsIrreducibleAction ρ) (hj : C.IsGenuineFactor ρ j) (hr : n.Coprime (r+1))
    (hl : C.HasUncorrectedLevel v)
    (hf : fixedSpace ((boundedAction ρ hn).comp (j.comp (C.datum.localEmbedding (.inl v))))
      (C.datum.liftedLevel (.inl v)) ≠ ⊥) :
    C.HasScalarTwistedPower v ((boundedAction ρ hn).comp j) hv := by
  let := C.topology
  have h := (C.factor_place_bounds hn hi hj hr v).2 ⟨hv,hl.1⟩ hf
  exact HasScalarFixedPairs.restrict_equiv (((boundedAction ρ hn).comp j).comp (C.twistedEmbedding v))
    _ (C.traceLocalEquiv v) _ _ _ _ (C.traceLocalEquiv_power v) (C.traceLocalEquiv_level v hv)
    (fun x => congrArg ((boundedAction ρ hn).comp j) (C.traceLocalEquiv_embedding v x)) h.fixedPairs

namespace LeviSummand
variable {C} {B : BlockShape (r+1)} {R : C.LeviQuotientData B}

/-- Nonvanishing of a summand at the split local Levi level. -/
def IsSphericalAt (T : C.LeviSummand B R) : Prop :=
  C.HasLeviFixed v hv B (boundedAction T.action T.norm_action)

variable {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {Q : C.LeviQuotientData (kpLeviShape l hs)} (S : C.LeviSummand (kpLeviShape l hs) Q)
local notation "L" => kpLeviShape l hs
local notation "Λ" => C.coveredLeviAutomorphicSubgroup L

private theorem scalars_of_fixed [CompleteSpace E] [Nontrivial E]
    (ρ : Representation ℂ (coveredLevi (kpNumberFieldAdelicProjection C.datum) L) E)
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (hi : IsIrreducibleAction ρ)
    (X : ∀ i, KPTraceCoverData hζ (l i+1) c)
    (h1 : KPMezoAssumptionOne n (r+1) c)
    (hl : ∀ i, (X i).HasUncorrectedLevel v) (hf : C.HasLeviFixed v hv L (boundedAction ρ hn))
    (hg : ∀ i, 0 < l i → (X i).IsGenuineFactor ρ (C.fullBlockInclusion L X i)) :
    C.HasBlockScalars v hv hs X (boundedAction ρ hn) := by
  intro i
  rcases Nat.eq_zero_or_pos (l i) with hz|hz
  · exact singleton_scalar C v hv hs X ρ hn hi h1 i hz
  have hle : l i + 1 ≤ r+1 :=
    (Finset.single_le_sum (f := fun j => l j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
  have har := h1 (l i+1) (Nat.succ_lt_succ hz) hle
  exact (X i).uncorrected_scalar v hv hn hi (hg i hz) har.1 (hl i)
    (C.fullBlockInclusion_fixed v hv L X i (boundedAction ρ hn) (hl i) hf)

theorem blockScalarsAt (h1 : KPMezoAssumptionOne n (r+1) c)
    (hl : C.HasUniformLevels v) (hf : S.IsSphericalAt v hv) :
    C.HasBlockScalars v hv hs (fun i => C.inRank (l i+1)) (boundedAction S.action S.norm_action) := by
  have := S.completeSpace
  have := S.nontrivial
  let X := fun i => C.inRank (l i+1)
  have le (i : Fin k) : l i + 1 ≤ r+1 :=
    (Finset.single_le_sum (f := fun j => l j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
  exact scalars_of_fixed (C := C) (hs := hs) v hv S.action S.norm_action S.irreducible_action X h1
    (fun i => hl (l i) (Nat.le_of_succ_le_succ (le i))) hf fun i hi =>
      S.genuineFactor X i (C.inRank_ε (l i+1)) (h1 (l i+1) (Nat.succ_lt_succ hi) (le i)).2

theorem sphericalModelAt (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1) (hk : 0 < k)
    (hl : C.HasUniformLevels v) (hf : S.IsSphericalAt v hv) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace (LeftCosetSpace Λ) := borel _
    let D := Q.2.2.val
    C.HasSphericalLeviModel v hv L (blockQuotientL2Action D.ν D.hν) S.val := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace (LeftCosetSpace Λ) := borel _
  have := S.completeSpace
  let D := Q.2.2.val
  have hsc := (S.blockScalarsAt v hv h1 hl hf).levi C v hv hs _
    (fun g => inner_map_map_of_norm S.norm_action g) S.action_coefficient h1 hr hk
  exact C.sphericalLeviModel v hv L (Z := S.val) (blockQuotientL2Action D.ν D.hν) S.action S.norm_action
    S.irreducible_action (fun _ _ => rfl) (fun g x => Lp.norm_compMeasurePreserving x (D.hν g))
    S.action_coefficient hsc hf

/-- The same exceptional set works for every summand with a nonzero fixed vector. -/
theorem localizedInductionAt (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1) (hk : 0 < k)
    (hl : C.HasUniformLevels v) (hf : S.IsSphericalAt v hv)
    {ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace (LeftCosetSpace Λ) := borel _
    let D := Q.2.2.val
    C.HasLocalizedInduction v hv L (blockQuotientL2Action D.ν D.hν) S.val ϖ (S.parameters v) := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace (LeftCosetSpace Λ) := borel _
  let D := Q.2.2.val
  exact C.inducedParameter_spec v hv L (blockQuotientL2Action D.ν D.hν) S.val
    (S.sphericalModelAt v hv h1 hr hk hl hf) hϖ

end LeviSummand
end Langlands.KazhdanPatterson.KPTraceCoverData
