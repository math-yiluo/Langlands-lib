import Langlands.Covering.KazhdanPatterson.KPLinearLiftCharacter
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof

/-! # The prescribed linear coefficient at fixed norm -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K w))}
  {ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker →* rootsOfUnity n K}
  {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
  {e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {V : Finset (Global.FinitePlace K)}

open Classical HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection)

set_option hygiene false in
local notation "I" => KPSphericalCuspidalFamily n r e V

variable (d : I → ℝ) (t : ℝ) (z : ∀ _ : V, CuspidalOperatorRealization.IsoClass K r → ℂ)
  (a : I → ℂ) (a₀ : PositiveRankCuspidalClass K → ℂ)

/-- The linear coefficient on all positive-rank cuspidal classes. On the classes of
spherical families it uses finite factors `z`, the norm label `d` and the infinite
trace `a`. On the remaining classes it leaves the supplied coefficient `a₀` intact. -/
def kpLinearCoefficient (C : PositiveRankCuspidalClass K) : ℂ :=
  if h : ∃ i : I, PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass = C then
    (if d h.choose = t then ∏ v, z v h.choose.val.1.isoClass else 0) * a h.choose
  else a₀ C

omit [NeZero n] in
theorem kpLinearCoefficient_of_outside {C : PositiveRankCuspidalClass K}
    (h : ∀ i : I, PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass ≠ C) :
    kpLinearCoefficient d t z a a₀ C = a₀ C := by
  unfold kpLinearCoefficient
  exact dite_eq_right (not_exists.mpr h)

variable (hd : ∀ i j : I, i.val.1.isoClass = j.val.1.isoClass → d i = d j)
  (ha : ∀ i j : I, i.val.1.isoClass = j.val.1.isoClass → a i = a j)

include hd ha

omit [NeZero n] in
/-- Evaluation is simultaneous over all presentations of the same cuspidal class. -/
theorem kpLinearCoefficient_apply (i : I) :
    kpLinearCoefficient d t z a a₀ (PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass) =
      (if d i = t then ∏ v, z v i.val.1.isoClass else 0) * a i := by
  unfold kpLinearCoefficient
  split
  · rename_i h
    have he := PositiveRankCuspidalClass.ofFixedRank_injective r h.choose_spec
    rw [hd _ _ he, ha _ _ he, he]
  · rename_i h
    exact (h ⟨i, rfl⟩).elim

variable (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
    (x y : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α x y) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w x y)⁻¹)

set_option hygiene false in
local notation "G" => fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension

include hcoeff
set_option maxHeartbeats 2600000 in
/-- For arbitrary finite tests, this one coefficient satisfies the linear prescription
for every family of local components and genuine lifts, at every spherical index. -/
theorem kpLinearCoefficient_eq
    (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r + 1) c) :
    ∀ (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ))),
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (D v).topology
    letI : ∀ v, IsTopologicalGroup ((G) v) := fun v => (D v).isTopologicalGroup
    letI : ∀ v, T2Space ((G) v) := fun v => (D v).t2Space
    letI : ∀ v, LocallyCompactSpace ((G) v) := fun v => (D v).locallyCompactSpace
    letI : ∀ v, TotallyDisconnectedSpace ((G) v) := fun v => by
      let F := (HeightOneSpectrum.adicAbv K v.1).Completion
      let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
      exact (D v).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    letI : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
    ∀ (μ : ∀ v, Measure ((G) v)) [hμ : ∀ v, (μ v).IsHaarMeasure] (f : ∀ v, SchwartzBruhat ((G) v))
      (i : I) (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
      (π : ∀ v : V, Representation ℂ
        (GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
      (U : V → Type) [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)]
      (τ : ∀ v, Representation ℂ ((G) v) (U v)),
      (∀ v : V, IsCuspidalRealizationLocalComponent i.val.1 v.1
          (MonoidHom.comp (π v) (Matrix.GeneralLinearGroup.map (e v.1).toRingHom)) ∧
        IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v.1)
          (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 hc ρ)
          (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c (D v)
          (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε) (τ v) (π v)) →
      ∀ ht : ∀ v, IsAdmissible (τ v),
        kpLinearCoefficient d t
          (fun v C => kpLinearLiftCharacter (e v.1) hε (D v) (μ v) C (f v)) a a₀
          (PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass) =
          (if d i = t then ∏ v, Character.distribution (μ v) (τ v) (ht v) (f v)
            else 0) * a i := by
  intro D μ hμ f i W _ _ π U _ _ τ h ht
  rw [kpLinearCoefficient_apply d t _ a a₀ hd ha i]
  congr 1
  split
  · apply Finset.prod_congr rfl
    intro v _
    rw [kpLinearLiftCharacter_eq hcoeff kpGoodRegularSupport hr h1 (D v) (μ v)
      (ht v) (h v).1 (h v).2]
  · rfl

end Langlands.KazhdanPatterson
