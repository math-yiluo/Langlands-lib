import Langlands.Covering.KazhdanPatterson.KPLinearOrbitalWord

/-! # Proper isobaric contributions to differences of Hecke word traces -/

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
open Langlands.Unramified Classical
local notation "W" => {v // v ∉ V}

private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

attribute [local instance] kpLinearFactorsCuspidalComplete
open Langlands.BaseChange KPSphericalCuspidalFamily NumberField IsDedekindDomain

set_option quotPrecheck false
local notation "Word" => List (W × Fin (r + 2) × Bool)
open GlobalClassFieldTheory.Reciprocity
open scoped NNReal
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option hygiene false in
local notation "Fv" => fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
set_option hygiene false in
local notation "M" => fun p : Global.FinitePlace K => GeneralLinear (r + 1) (Fv p)
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (M p) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
variable (e : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion)
  (he : ∀ p, Continuous (e p) ∧ Continuous (e p).symm)
  (f : ∀ p : V, SchwartzBruhat (M p.val)) (d : KPLinearIndex K r → ℝ) (t : ℝ)

local notation "P" => W → Eigenvalues (r + 1)
local notation "A" => PositiveRankCuspidalClass K

/-- An absolutely summable expansion on every word with bounded standard
scalars and only proper isobaric products on its support. -/
def KPProperWordExpansion (V : Finset (Global.FinitePlace K)) (r : ℕ)
    (F : List ({v // v ∉ V} × Fin (r + 2) × Bool) → ℂ) : Prop :=
  ∃ (J : Type) (q : J → ℂ) (z : J → {v // v ∉ V} → Eigenvalues (r + 1)),
    (∀ w : {v // v ∉ V}, ∀ j : Fin (r+2), ∃ R : ℝ, ∀ x : J, q x ≠ 0 →
      ‖standardHeckeScalar (padicField w.val) (z x w) j‖ ≤ R) ∧
    (∀ l, HasSum (fun x => q x * (l.map (heckeLetters (z x))).prod) (F l)) ∧
    ∀ x, q x ≠ 0 → ∃ k, k ≠ 1 ∧ ∃ a : Fin k → PositiveRankCuspidalClass K,
      KPIsobaricBlockProduct (V := V) a (z x)

namespace KPProperWordExpansion

variable {V} {F F' : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ}

theorem add (h : KPProperWordExpansion V r F) (h' : KPProperWordExpansion V r F') :
    KPProperWordExpansion V r (fun l => F l + F' l) := by
  obtain ⟨J, q, z, hb, hs, hz⟩ := h
  obtain ⟨J', q', z', hb', hs', hz'⟩ := h'
  refine ⟨J ⊕ J', Sum.elim q q', Sum.elim z z', ?_, fun l => ?_, ?_⟩
  · intro w j
    obtain ⟨a, ha⟩ := hb w j
    obtain ⟨b, hb⟩ := hb' w j
    refine ⟨max a b, ?_⟩
    rintro (x | x) hx
    · exact (ha x hx).trans (le_max_left _ _)
    · exact (hb x hx).trans (le_max_right _ _)
  · exact HasSum.sum (f := fun x => Sum.elim q q' x *
      (l.map (heckeLetters (Sum.elim z z' x))).prod) (hs l) (hs' l)
  · rintro (x | x)
    · exact hz x
    · exact hz' x

theorem mul_left (h : KPProperWordExpansion V r F) (a : ℂ) :
    KPProperWordExpansion V r (fun l => a * F l) := by
  obtain ⟨J, q, z, hb, hs, hz⟩ := h
  have hn (x : J) (hx : a * q x ≠ 0) : q x ≠ 0 := right_ne_zero_of_mul hx
  refine ⟨J, fun x => a * q x, z, ?_, ?_, fun x hx => hz x (hn x hx)⟩
  · intro w j
    obtain ⟨b, hb⟩ := hb w j
    exact ⟨b, fun x hx => hb x (hn x hx)⟩
  · intro l
    simpa only [mul_assoc] using (hs l).mul_left a

theorem sub (h : KPProperWordExpansion V r F) (h' : KPProperWordExpansion V r F') :
    KPProperWordExpansion V r (fun l => F l - F' l) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (h'.mul_left (-1))

end KPProperWordExpansion

variable {n : ℕ} [NeZero n] {c : ℤ} {X : Type}

/-- A proper expansion of the normalized orbital trace difference suffices
for simultaneous word comparison, with the local trace scales on the linear tests. -/
theorem KPSphericalCuspidalFamily.CoverWordSpectrum.compare_orbital
    (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r + 1) c)
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n) (a : V → ℝ≥0)
    {L : KPSphericalCuspidalFamily n r e V → X → Prop} {b : X → ℂ} {u : X → P} {s : Word → ℂ}
    (h : CoverWordSpectrum L b u s)
    (hd : KPProperWordExpansion V r (fun l => kpOrbitalWordScale V n a r *
      kpLinearRestrictedWordTrace V g (kpLinearCompletionTests e he V f) d t l - s l)) :
    ∃ (J : Type) (q : J → ℂ) (z : X ⊕ A ⊕ J → P),
      SupportedWordComparison L b (kpLinearRestrictedWeight V g (kpLinearCompletionTests e he V
        (fun p => kpMatchedTraceScale (Fv p.val) (r+1) n c (a p) • f p)) d t) q z := by
  obtain ⟨J, q, z, hq, hs, hz⟩ := hd
  refine ⟨J, q, _, CoverWordSpectrum.compare_restricted V g _ d t h q z hq ?_ hz⟩
  intro l
  rw [kpLinearRestrictedWordTrace_orbital V g e he f d t hr h1 hv a l]
  exact hs l

end Langlands.KazhdanPatterson
