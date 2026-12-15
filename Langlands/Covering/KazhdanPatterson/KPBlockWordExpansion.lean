import Langlands.Covering.KazhdanPatterson.KPIsobaricWordExpansion
import Langlands.Covering.KazhdanPatterson.KPLowerBlockProduct

/-! # Induction on the ranks of the correction terms -/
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

variable {V : Finset (Global.FinitePlace K)}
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

/-- Corrections before transfer of the lower rank systems. A supported term
may already be a proper isobaric product or may factor into systems from `R`. -/
def KPBlockWordExpansion (R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)),
    ({v // v ∉ U} → Eigenvalues (s+1)) → Prop) (V : Finset (Global.FinitePlace K)) (r : ℕ)
    (F : List ({v // v ∉ V} × Fin (r + 2) × Bool) → ℂ) : Prop :=
  ∃ (J : Type) (q : J → ℂ) (z : J → {v // v ∉ V} → Eigenvalues (r + 1)),
    (∀ w : {v // v ∉ V}, ∀ j : Fin (r+2), ∃ B : ℝ, ∀ x : J, q x ≠ 0 →
      ‖standardHeckeScalar (padicField w.val) (z x w) j‖ ≤ B) ∧
    (∀ l, HasSum (fun x => q x * (l.map (heckeLetters (z x))).prod) (F l)) ∧
    ∀ x, q x ≠ 0 → (∃ k, k ≠ 1 ∧ ∃ a : Fin k → PositiveRankCuspidalClass K,
      KPIsobaricBlockProduct (V := V) a (z x)) ∨
      ∃ (k : ℕ) (m : Fin k → ℕ) (U : Fin k → Finset (Global.FinitePlace K))
        (p : ∀ i, {v // v ∉ U i} → Eigenvalues (m i + 1)),
        (∀ i, R (m i) (U i) (p i)) ∧ KPLowerBlockProduct (V := V) (z x) m U p

variable {R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)),
    ({v // v ∉ U} → Eigenvalues (s+1)) → Prop}

theorem KPBlockWordExpansion.of_lower {F : Word → ℂ} (h : KPBlockWordExpansion R V r F)
    (ih : ∀ s < r, ∀ U p, R s U p → ∃ D, KPHasIsobaricParameters (V := U) D p) :
    KPProperWordExpansion V r F := by
  obtain ⟨J,q,z,hb,hs,hz⟩ := h
  refine ⟨J,q,z,hb,hs,fun x hx => ?_⟩
  rcases hz x hx with h | ⟨k,m,U,p,hr,hp⟩
  · exact h
  · exact hp.proper fun i => ih (m i) (hp.rank_lt i) (U i) (p i) (hr i)

/-- A family of parameters for induction. Each member has isobaric data
already or occurs with positive weight in a test whose signed discrepancy
from the linear cuspidal trace consists of block terms. -/
def KPBlockTraceInduction (R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)),
    ({v // v ∉ U} → Eigenvalues (s+1)) → Prop) : Prop :=
  ∀ (r : ℕ) (V : Finset (Global.FinitePlace K)) (p : {v // v ∉ V} → Eigenvalues (r+1)),
    R r V p → (∃ D, KPHasIsobaricParameters (V := V) D p) ∨
    ∃ (X : Type) (b : X → ℂ) (u : X → {v // v ∉ V} → Eigenvalues (r+1)) (x : X)
      (F : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ)
      (g : SmoothCompactKernel K (r + 1))
      (f : ∀ v : Global.FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))
      (d : KPLinearIndex K r → ℝ) (t : ℝ) (a : ℂ),
      u x = p ∧ 0 < (b x).re ∧ (∀ y, u y = p → 0 ≤ (b y).re) ∧
      (∀ w : {v // v ∉ V}, ∀ j : Fin (r+2), ∃ B : ℝ, ∀ y, b y ≠ 0 →
        ‖standardHeckeScalar (padicField w.val) (u y w) j‖ ≤ B) ∧
      (∀ l, HasSum (fun y => b y * (l.map (heckeLetters (u y))).prod) (F l)) ∧
      KPBlockWordExpansion R V r (fun l => a * kpLinearRestrictedWordTrace V g f d t l - F l)

theorem KPBlockTraceInduction.isobaric (h : KPBlockTraceInduction R) (r : ℕ) :
    ∀ V p, R r V p → ∃ D, KPHasIsobaricParameters (V := V) D p := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro V p hp
    rcases h r V p hp with hh | ⟨X,b,u,x,F,g,f,d,t,a,rfl,hx,hn,hb,hs,ht⟩
    · exact hh
    · exact kpDetectIsobaricParameter
        (kpIsobaricWordExpansion_of_proper V g f d t a (ht.of_lower ih)) b u hb hs x hx hn

theorem KPBlockWordExpansion.proper {F : Word → ℂ} (h : KPBlockWordExpansion R V r F)
    (hi : KPBlockTraceInduction R) : KPProperWordExpansion V r F :=
  h.of_lower fun s _ => hi.isobaric s

end Langlands.KazhdanPatterson
