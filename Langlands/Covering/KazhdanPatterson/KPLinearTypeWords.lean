import Langlands.Covering.KazhdanPatterson.KPLinearUnitDet

/-! # Ordinary Hecke words weighted by values on archimedean types -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open Langlands.Correspondence CompletionPadic

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
variable (V : Finset (Global.FinitePlace K))
  (f : ∀ v : Global.FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))
  (d : KPLinearIndex K r → ℝ) (t : ℝ)

open Langlands.Unramified Classical
local notation "W" => {v // v ∉ V}

private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

attribute [local instance] kpLinearFactorsCuspidalComplete
open Langlands.BaseChange KPSphericalCuspidalFamily NumberField IsDedekindDomain
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

set_option quotPrecheck false
local notation "Word" => List (W × Fin (r + 2) × Bool)
open ArchimedeanUnitary

/-- The finite local trace product, including the outside and label conditions. -/
def kpLinearFiniteProduct (S : KPLinearIndex K r) : ℂ :=
  if KPLinearSupport r V (kpLinearClass S) ∧ d S = t then
    ∏ v ∈ V, Character.distribution (localHaar K r v) ((kpLinearFactors S).ρ v)
      ((kpLinearFactors S).admissible v) (f v) else 0

theorem kpLinearRestrictedWeight_factor (S : KPLinearIndex K r) (g : SmoothCompactKernel K (r+1)) :
    kpLinearRestrictedWeight V g f d t (kpLinearClass S) =
      kpLinearFiniteProduct V f d t S * operatorTrace (kpLinearInfiniteOperator S g) := by
  unfold kpLinearFiniteProduct
  by_cases hs : KPLinearSupport r V (kpLinearClass S)
  · simp only [and_iff_right hs]
    obtain ⟨T,hT,_,s,hV,h⟩ := hs
    rw [PositiveRankCuspidalClass.ofFixedRank_injective r hT] at h
    exact kpLinearRestrictedWeight_apply V g f d t S h hV
  · rw [ite_eq_right (fun h => hs h.1), zero_mul]
    exact not_ne_iff.mp (fun hh => hs (kpLinearRestrictedWeight_support V g f d t _ hh))

/-- The ordinary word evaluated with a scalar function on the cuspidal indices. -/
def kpLinearTypeWord (v : KPLinearIndex K r → ℂ) (l : Word) : ℂ :=
  ∑' S, kpLinearFiniteProduct V f d t S * v S *
    (l.map (heckeLetters (kpLinearParameters r V (kpLinearClass S)))).prod

theorem kpLinearTypeWord_hasSum_of_kernel (v : KPLinearIndex K r → ℂ) (g : SmoothCompactKernel K (r+1))
    (hv : ∀ S, d S = t → operatorTrace (kpLinearInfiniteOperator S g) = v S) (l : Word) :
    HasSum (fun S => kpLinearFiniteProduct V f d t S * v S *
      (l.map (heckeLetters (kpLinearParameters r V (kpLinearClass S)))).prod)
      (kpLinearRestrictedWordTrace V g f d t l) := by
  have h := kpLinearRestrictedWordTrace_hasSum V g f d t l
  have hz (x : PositiveRankCuspidalClass K)
      (hx : x ∉ Set.range (kpLinearClass (K := K) (r := r))) :
      kpLinearRestrictedWeight V g f d t x * (l.map (heckeLetters (kpLinearParameters r V x))).prod = 0 := by
    rw [kpLinearRestrictedWeight, kpLinearTraceWeight_outside _ _ _ _ hx, mul_zero, zero_mul]
  have h' := ((kpLinearIndex_injective K r).hasSum_iff hz).mpr h
  refine h'.congr_fun fun S => ?_
  symm
  change kpLinearRestrictedWeight V g f d t (kpLinearClass S) * _ = _
  rw [kpLinearRestrictedWeight_factor]
  by_cases hs : d S = t
  · rw [hv S hs]
    rfl
  · simp [kpLinearFiniteProduct, hs]

theorem kpLinearTypeWord_eq_of_kernel (v : KPLinearIndex K r → ℂ) (g : SmoothCompactKernel K (r+1))
    (hv : ∀ S, d S = t → operatorTrace (kpLinearInfiniteOperator S g) = v S) :
    kpLinearTypeWord V f d t v = kpLinearRestrictedWordTrace V g f d t := by
  funext l
  exact (kpLinearTypeWord_hasSum_of_kernel V f d t v g hv l).tsum_eq

variable {d t}

/-- One test works simultaneously for all words, all finite sets and all finite tests. -/
theorem KPLinearFiniteTypes.realize (hf : KPLinearFiniteTypes d t) (v : KPLinearIndex K r → ℂ)
    (hv : ∀ S T, d S = t → d T = t → UnitarilyEquivalent (kpLinearInfiniteRepresentation S)
        (kpLinearInfiniteRepresentation T) → v S = v T) :
    ∃ g : KPUnitDetTest K (Nat.succ_pos r),
      (∀ S, d S = t → operatorTrace (kpLinearInfiniteOperator S g.lift) = v S) ∧
      ∀ V f, kpLinearTypeWord V f d t v = kpLinearRestrictedWordTrace V g.lift f d t := by
  obtain ⟨g,hg⟩ := hf.interpolate v hv
  exact ⟨g,hg,fun V f => kpLinearTypeWord_eq_of_kernel V f d t v _ hg⟩

theorem KPLinearFiniteTypes.hasSum (hf : KPLinearFiniteTypes d t) (v : KPLinearIndex K r → ℂ)
    (hv : ∀ S T, d S = t → d T = t → UnitarilyEquivalent (kpLinearInfiniteRepresentation S)
        (kpLinearInfiniteRepresentation T) → v S = v T) (l : Word) :
    HasSum (fun S => kpLinearFiniteProduct V f d t S * v S *
      (l.map (heckeLetters (kpLinearParameters r V (kpLinearClass S)))).prod)
      (kpLinearTypeWord V f d t v l) := by
  obtain ⟨g,hg,he⟩ := hf.realize v hv
  rw [he V f]
  exact kpLinearTypeWord_hasSum_of_kernel V f d t v g.lift hg l

/-- Convergence of the series without an archimedean trace factor. -/
theorem KPLinearFiniteTypes.summable (hf : KPLinearFiniteTypes d t) (l : Word) :
    Summable (fun S => kpLinearFiniteProduct V f d t S *
      (l.map (heckeLetters (kpLinearParameters r V (kpLinearClass S)))).prod) := by
  simpa only [mul_one] using (hf.hasSum V f (fun _ => 1) (fun _ _ _ _ _ => rfl) l).summable

/-- Bounded multipliers may distinguish even equivalent archimedean factors. -/
theorem KPLinearFiniteTypes.hasSum_bounded (hf : KPLinearFiniteTypes d t) (v : KPLinearIndex K r → ℂ)
    {C : ℝ} (hv : ∀ S, d S = t → ‖v S‖ ≤ C) (l : Word) :
    HasSum (fun S => kpLinearFiniteProduct V f d t S * v S *
      (l.map (heckeLetters (kpLinearParameters r V (kpLinearClass S)))).prod)
      (kpLinearTypeWord V f d t v l) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded ((hf.summable V f l).norm.mul_right C) ?_
  intro S
  by_cases hs : d S = t
  · rw [mul_right_comm, norm_mul]
    exact mul_le_mul_of_nonneg_left (hv S hs) (norm_nonneg _)
  · simp [kpLinearFiniteProduct, hs]

end Langlands.KazhdanPatterson
