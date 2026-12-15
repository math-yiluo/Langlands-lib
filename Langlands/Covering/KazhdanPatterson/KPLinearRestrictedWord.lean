import Langlands.Covering.KazhdanPatterson.KPLinearRestrictedWeight
import Langlands.Covering.KazhdanPatterson.KPTraceLinearWord
import Langlands.Covering.KazhdanPatterson.KPTameDiscreteSpectrum

/-! # The linear restricted contribution to the comparison of Hecke words -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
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
variable (V : Finset (Global.FinitePlace K)) (g : SmoothCompactKernel K (r + 1))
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
local notation "P" => W → Eigenvalues (r + 1)
local notation "A" => PositiveRankCuspidalClass K

/-- The selected word trace with the same product normalization as the
restricted weights. The word can contain several letters at one place. -/
def kpLinearRestrictedWordTrace (l : Word) : ℂ :=
  kpLinearNormalization K r * kpTraceLinearWordTrace (kpLinearRestrictedAction V g f) d t l

/-- The weight expansion runs over all positive rank cuspidal classes,
extending the class sum over the outside level by zero. -/
theorem kpLinearRestrictedWordTrace_hasSum (l : Word) :
    HasSum (fun x : A => kpLinearRestrictedWeight V g f d t x *
      (l.map (heckeLetters (kpLinearParameters r V x))).prod)
      (kpLinearRestrictedWordTrace V g f d t l) := by
  have h := (kpTraceLinearWord_hasSum _ d t (kpLinearRestrictedAction_fixed V g f)
    (kpLinearRestrictedAction_traceClass V g f) l).2
  refine (Subtype.val_injective.hasSum_iff (g := (Subtype.val : kpTraceLinearIndex r V → A)) ?_).mp ?_
  · intro x hx
    have hz : kpLinearRestrictedWeight V g f d t x = 0 := by
      by_contra hn
      exact hx ⟨⟨x, kpLinearRestrictedWeight_support V g f d t x hn⟩, rfl⟩
    rw [hz, zero_mul]
  · exact (h.mul_left (kpLinearNormalization K r)).congr_fun fun x => mul_assoc _ _ _

theorem kpLinearRestrictedWeight_bound (w : W) (j : Fin (r + 2)) :
    ∃ M : ℝ, ∀ x : A, kpLinearRestrictedWeight V g f d t x ≠ 0 →
      ‖standardHeckeScalar (padicField w.val) (kpLinearParameters r V x w) j‖ ≤ M := by
  let E := padicField w.val
  let a := standardHeckeElement E r j
  refine ⟨∫ y, ‖a y‖ ∂sphericalHaar E r, fun x hx => ?_⟩
  obtain ⟨χ, hχ⟩ := (satakeCharacter _ E r).1 (kpLinearParameters r V x w)
  rw [← hχ j]
  exact ((kpLinearRestrictedWeight_support V g f d t x hx).unitary w |>.bound_star hχ a).1

variable {n : ℕ} {e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {X J : Type}

/-- With the linear restricted test, the outstanding word equality is an
expansion of the difference by proper isobaric terms. -/
theorem KPSphericalCuspidalFamily.CoverWordSpectrum.compare_restricted
    {L : KPSphericalCuspidalFamily n r e V → X → Prop} {b : X → ℂ} {u : X → P} {s : Word → ℂ}
    (h : CoverWordSpectrum L b u s) (q : J → ℂ) (z : J → P)
    (hq : ∀ w : W, ∀ j : Fin (r+2), ∃ M : ℝ, ∀ x : J, q x ≠ 0 →
      ‖standardHeckeScalar (padicField w.val) (z x w) j‖ ≤ M)
    (hs : ∀ l : Word, HasSum (fun x => q x * (l.map (heckeLetters (z x))).prod)
      (kpLinearRestrictedWordTrace V g f d t l - s l))
    (hz : ∀ x, q x ≠ 0 → ∃ k, k ≠ 1 ∧ ∃ a : Fin k → A, KPIsobaricBlockProduct (V := V) a (z x)) :
    SupportedWordComparison L b (kpLinearRestrictedWeight V g f d t) q
      (Sum.elim u (Sum.elim (kpLinearParameters r V) z)) :=
  h.compare _ q _ z (kpLinearRestrictedWeight_bound V g f d t) hq
    (fun l => ⟨_, kpLinearRestrictedWordTrace_hasSum V g f d t l, hs l⟩)
    (fun i _ => kpLinearParameters_prescribed i)
    (fun x hx => (kpLinearRestrictedWeight_support V g f d t x hx).isobaric) hz

end Langlands.KazhdanPatterson
