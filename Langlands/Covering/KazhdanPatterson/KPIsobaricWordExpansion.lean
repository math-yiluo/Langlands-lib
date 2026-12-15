import Langlands.Covering.KazhdanPatterson.KPProperWordExpansion

/-! # Isobaric parameters detected by positive trace weights -/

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

/-- A bounded word expansion supported on parameters of arbitrary isobaric data. -/
def KPIsobaricWordExpansion (V : Finset (Global.FinitePlace K)) (r : ℕ)
    (F : List ({v // v ∉ V} × Fin (r + 2) × Bool) → ℂ) : Prop :=
  ∃ (J : Type) (q : J → ℂ) (z : J → {v // v ∉ V} → Eigenvalues (r + 1)),
    (∀ w : {v // v ∉ V}, ∀ j : Fin (r+2), ∃ R : ℝ, ∀ x : J, q x ≠ 0 →
      ‖standardHeckeScalar (padicField w.val) (z x w) j‖ ≤ R) ∧
    (∀ l, HasSum (fun x => q x * (l.map (heckeLetters (z x))).prod) (F l)) ∧
    ∀ x, q x ≠ 0 → ∃ D, KPHasIsobaricParameters (V := V) D (z x)

/-- Passing from a normalized difference to the covering trace. -/
theorem kpIsobaricWordExpansion_of_proper (a : ℂ) {F : Word → ℂ}
    (h : KPProperWordExpansion V r (fun l => a * kpLinearRestrictedWordTrace V g f d t l - F l)) :
    KPIsobaricWordExpansion V r F := by
  obtain ⟨J, q, z, hb, hs, hz⟩ := h
  let b := kpLinearRestrictedWeight V g f d t
  let c : A ⊕ J → ℂ := Sum.elim (fun x => a * b x) (-q)
  let u := Sum.elim (kpLinearParameters r V) z
  refine ⟨A ⊕ J, c, u, ?_, ?_, ?_⟩
  · intro w j
    obtain ⟨R, hR⟩ := kpLinearRestrictedWeight_bound V g f d t w j
    obtain ⟨S, hS⟩ := hb w j
    refine ⟨max R S, ?_⟩
    rintro (x|x) hx
    · exact (hR x (right_ne_zero_of_mul hx)).trans (le_max_left _ _)
    · exact (hS x (neg_ne_zero.mp hx)).trans (le_max_right _ _)
  · intro l
    let G := fun x => c x * (l.map (heckeLetters (u x))).prod
    have hl : HasSum (G ∘ Sum.inl) (a * kpLinearRestrictedWordTrace V g f d t l) := by
      apply ((kpLinearRestrictedWordTrace_hasSum V g f d t l).mul_left a).congr_fun
      intro x
      exact mul_assoc a (b x) _
    have hr : HasSum (G ∘ Sum.inr) (-(a * kpLinearRestrictedWordTrace V g f d t l - F l)) := by
      apply (hs l).neg.congr_fun
      intro x
      exact neg_mul (q _) _
    simpa only [← sub_eq_add_neg, sub_sub_cancel] using HasSum.sum (f := G) hl hr
  · rintro (x|x) hx
    · exact ⟨_,(kpLinearRestrictedWeight_support V g f d t x (right_ne_zero_of_mul hx)).isobaric⟩
    · obtain ⟨k, _, a, ha⟩ := hz x (neg_ne_zero.mp hx)
      exact ⟨_,ha.isobaric⟩

variable {V} {X : Type}

omit [CompactSpace (AdeleQuotient K)] in
private theorem negative_in_fibre {Y : Type} (c : Y → ℂ) (v : Y → P)
    (hb : ∀ w : W, ∀ j : Fin (r+2), ∃ R : ℝ, ∀ y, c y ≠ 0 →
      ‖standardHeckeScalar (padicField w.val) (v y w) j‖ ≤ R)
    (hs : ∀ l : Word, HasSum (fun y => c y * (l.map (heckeLetters (v y))).prod) 0)
    (x : Y) (hx : 0 < (c x).re) : ∃ y, v y = v x ∧ (c y).re < 0 := by
  let S := {y | c y ≠ 0}
  let u : S → P := fun y => v y.val
  have hm : BoundedWordMoments (heckeLetters ∘ u) (fun y : S => c y.val) := by
    apply heckeLetters_bounded
    · intro w j
      obtain ⟨R,hR⟩ := hb w j
      exact ⟨R,fun y => hR y.val y.property⟩
    · intro l
      refine (Subtype.val_injective.hasSum_iff
        (g := (Subtype.val : S → Y)) (f := fun y => c y * (l.map (heckeLetters (v y))).prod) ?_).mpr (hs l)
      intro y hy
      have hz : c y = 0 := Classical.byContradiction fun h => hy ⟨⟨y,h⟩,rfl⟩
      exact mul_eq_zero_of_left hz _
  have hx' : c x ≠ 0 := fun h => (ne_of_gt hx) (by rw [h]; rfl)
  let x' : S := ⟨x,hx'⟩
  have ht := Complex.hasSum_re (hm.fibre (heckeLetters (v x)))
  by_contra! h
  refine hx.not_ge (le_hasSum ht ⟨x',rfl⟩ ?_)
  intro y _
  exact h y.val.val (heckeLetters_injective y.property)

/-- Nonnegativity is needed only on the fibre of the detected term. -/
theorem kpDetectIsobaricParameter {F : Word → ℂ} (h : KPIsobaricWordExpansion V r F)
    (b : X → ℂ) (u : X → P)
    (hb : ∀ w : W, ∀ j : Fin (r+2), ∃ R : ℝ, ∀ y, b y ≠ 0 →
      ‖standardHeckeScalar (padicField w.val) (u y w) j‖ ≤ R)
    (hs : ∀ l : Word, HasSum (fun y => b y * (l.map (heckeLetters (u y))).prod) (F l))
    (x : X) (hx : 0 < (b x).re) (hn : ∀ y, u y = u x → 0 ≤ (b y).re) :
    ∃ D, KPHasIsobaricParameters (V := V) D (u x) := by
  obtain ⟨J,q,z,hq,ht,hz⟩ := h
  let c : X ⊕ J → ℂ := Sum.elim b (-q)
  let v := Sum.elim u z
  suffices ∃ y, v y = v (.inl x) ∧ (c y).re < 0 by
    obtain ⟨y|y, he, hh⟩ := this
    · exact False.elim ((hn y he).not_gt hh)
    · change z y = u x at he
      rw [← he]
      apply hz y
      intro hy
      change (-q y).re < 0 at hh
      simp [hy] at hh
  refine negative_in_fibre c v ?_ ?_ (.inl x) hx
  · intro w j
    obtain ⟨R,hR⟩ := hb w j
    obtain ⟨S,hS⟩ := hq w j
    refine ⟨max R S, ?_⟩
    rintro (y|y) hy
    · exact (hR y hy).trans (le_max_left _ _)
    · exact (hS y (neg_ne_zero.mp hy)).trans (le_max_right _ _)
  · intro l
    let G := fun y => c y * (l.map (heckeLetters (v y))).prod
    have hr : HasSum (G ∘ Sum.inr) (-(F l)) := by
      apply (ht l).neg.congr_fun
      intro y
      exact neg_mul (q _) _
    simpa only [add_neg_cancel] using HasSum.sum (f := G) (hs l) hr

end Langlands.KazhdanPatterson
