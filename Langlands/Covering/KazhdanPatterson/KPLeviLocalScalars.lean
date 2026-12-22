import Langlands.Covering.KazhdanPatterson.KPLeviSummandScalars

/-! # Local scalar fixed pairs for genuine discrete Levi summands -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 60000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear Langlands.Analysis Langlands.UnitaryOccurrence Filter
open Global KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical _root_.InnerProductSpace
open private tameDiagonal from Langlands.Covering.KazhdanPatterson.KPTameSeriesPair
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)
  (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "D" => C.tameSplit v hv
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "z" B:arg => coveredLeviCoefficient P B (inl C.datum.cocycle) (kpNumberFieldAdelicProjection_inl C.datum)

/-- Spherical scalarity of an adelic action at a tame place, on all pairs
of vectors fixed by the local Levi level. -/
def HasLocalLeviScalars (B : BlockShape (r+1)) (π : coveredLevi P B →* (E →L[ℂ] E)) : Prop :=
  HasScalarFixedPairs (π.comp (C.twistedLeviEmbedding v B))
    ((D).lift.range.comap (leviPreimage B σ).subtype)

theorem twistedLeviEmbedding_coefficient (B : BlockShape (r+1)) (a) :
    C.twistedLeviEmbedding v B (leviPreimageCoefficientInclusion B σ a) =
      (z B) ((kpFinitePlaceCoefficientEquiv hζ v).symm a) :=
  Subtype.ext (C.twistedEmbedding_inl v a)

variable {l : Fin k → ℕ} (hs : ∑ i, (l i + 1) = r+1)
  (X : ∀ i, KPTraceCoverData hζ (l i + 1) c)
local notation "L" => kpLeviShape l hs

/-- Pass from the lower rank scalar tests to the whole local Levi, using
the normalized integral levels and the genuine action of the coefficient group. -/
theorem HasBlockScalars.levi {π : coveredLevi P L →* (E →L[ℂ] E)}
    (h : C.HasBlockScalars v hv hs X π) (hu : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hg : ∀ a x, π ((z L) a) x = (C.ε.val a : ℂ) • x)
    (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1) (hk : 0 < k) :
    C.HasLocalLeviScalars v hv L π := by
  let m := C.twistedLeviMap v hs X
  have hp := h.localize C v hv hs X m
  refine HasScalarPowerBlocks.levi (ε := εv) m (kpFinitePlace_rootsOfUnity_pow v) hk hp
    (fun i => tameDiagonal (X i) v) (fun g => hu _) ?_
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (Or.inr rfl) h1 hr
    (WeilHilbertSymbol.kpFinitePlace_residue_natCast_ne_zero v hv) (C.tameSplit_normalized v hv)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv)
    (fun i => (X i).tameSplit_normalized v hv)
  intro a x
  exact (congrArg (fun g => π g x) (C.twistedLeviEmbedding_coefficient v L a)).trans (hg _ x)

/-- Scalar fixed pairs at almost all tame places. -/
def HasLeviScalars (B : BlockShape (r+1)) (ρ : Representation ℂ (coveredLevi P B) E)
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) : Prop :=
  ∀ᶠ w : Global.FinitePlace K in cofinite, ∀ hw : Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n,
    C.HasLocalLeviScalars w hw B (boundedAction ρ hn)

theorem leviScalars_of_factors [CompleteSpace E] [Nontrivial E]
    (ρ : Representation ℂ (coveredLevi P L) E) (hn : ∀ m x, ‖ρ m x‖ = ‖x‖)
    (hi : IsIrreducibleAction ρ) (hg : ∀ a x, ρ ((z L) a) x = (C.ε.val a : ℂ) • x)
    (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1) (hk : 0 < k)
    (hf : ∀ i, 0 < l i → (X i).IsGenuineFactor ρ (C.fullBlockInclusion L X i)) :
    C.HasLeviScalars L ρ hn :=
  (C.eventually_blockScalars_of_factors hs X ρ hn hi h1 hf).mono fun w hw ht =>
    (hw ht).levi C w ht hs X (fun g => inner_map_map_of_norm hn g) hg h1 hr hk

namespace LeviSummand
variable {C hs} {Q : C.LeviQuotientData (kpLeviShape l hs)} (S : C.LeviSummand (kpLeviShape l hs) Q)

/-- For an irreducible genuine summand of the Levi quotient, the local
spherical coefficients are scalar at almost every tame finite place. -/
theorem leviScalars (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1) (hk : 0 < k) :
    C.HasLeviScalars L S.action S.norm_action :=
  have := S.completeSpace
  have := S.nontrivial
  let Y := fun i => C.inRank (l i+1)
  C.leviScalars_of_factors hs Y S.action S.norm_action S.irreducible_action S.action_coefficient
    h1 hr hk fun i hi =>
      have hle : l i + 1 ≤ r+1 :=
        (Finset.single_le_sum (f := fun j => l j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
      S.genuineFactor Y i (C.inRank_ε (l i+1)) (h1 (l i+1) (Nat.succ_lt_succ hi) hle).2

end LeviSummand
end Langlands.KazhdanPatterson.KPTraceCoverData
