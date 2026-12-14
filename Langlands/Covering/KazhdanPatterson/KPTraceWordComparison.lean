import Langlands.Covering.KazhdanPatterson.KPTraceSatakeFamily

/-! # Isolation by standard Hecke operators and their adjoints -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Global CompletionPadic Langlands.Unramified Langlands.Correspondence
open Langlands.TraceFormula KPSphericalCuspidalFamily

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {r : ℕ} {V : Finset (FinitePlace K)} {J : Type}

local notation "I" => kpTraceLinearIndex r V
local notation "W" => {v // v ∉ V}
local notation "P" => W → Eigenvalues (r + 1)
local notation "D" => W × Fin (r + 2) × Bool
set_option quotPrecheck false
local notation "L" => fun i : I => kpLinearParameters r V i.val

/-- Compare words in the standard spherical Hecke operators and their adjoints.
Bounds for covering parameters are required only on the support of the coefficients. -/
def kpTraceWordComparison (u : J → P) (a : I → ℂ) (b : J → ℂ) : Prop :=
  (∀ w : W, ∀ k : Fin (r + 2), ∃ M : ℝ, ∀ j, b j ≠ 0 →
    ‖standardHeckeScalar (padicField w.val) (u j w) k‖ ≤ M) ∧
  ∀ l : List D, ∃ t : ℂ,
    HasSum (fun i => a i * (l.map (heckeLetters ((L) i))).prod) t ∧
    HasSum (fun j => b j * (l.map (heckeLetters (u j))).prod) t

variable {u : J → {v // v ∉ V} → Eigenvalues (r + 1)}
  {a : kpTraceLinearIndex r V → ℂ} {b : J → ℂ}

private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance

private theorem linear_bound (w : W) (k : Fin (r + 2)) :
    ∃ B : ℝ, ∀ i : I, ‖standardHeckeScalar (padicField w.val) ((L) i w) k‖ ≤ B := by
  let x := standardHeckeElement (padicField w.val) r k
  refine ⟨∫ g, ‖x g‖ ∂sphericalHaar (padicField w.val) r, fun i => ?_⟩
  rw [← kpSatakeEvaluation_spec (padicField w.val) _ k]
  exact ((i.property.unitary w).bound_star (kpSatakeEvaluation_spec _ _) x).1

set_option maxHeartbeats 1400000 in
/-- Equality of word traces isolates a single linear class. The covering terms
need no unitarity hypothesis on a linear transfer. -/
theorem kpTraceWordComparison.fiber (h : kpTraceWordComparison u a b) (i₀ : I) :
    HasSum (fun j : kpTraceFiber (kpTraceSatakeFamily u) i₀ => b j.val) (a i₀) := by
  classical
  let c : J ⊕ I → ℂ := Sum.elim b (-a)
  let p : J ⊕ I → P := Sum.elim (fun j => if b j = 0 then (L) i₀ else u j) (L)
  have hm : BoundedWordMoments (heckeLetters ∘ p) c := by
    apply heckeLetters_bounded
    · intro w k
      obtain ⟨M, hM⟩ := h.1 w k
      obtain ⟨B, hB⟩ := linear_bound w k
      refine ⟨max M B, ?_⟩
      rintro (j | i)
      · simp only [p, Sum.elim_inl]
        split
        · exact le_max_of_le_right (hB i₀)
        · exact le_max_of_le_left (hM j ‹_›)
      · exact le_max_of_le_right (hB i)
    · intro l
      obtain ⟨t, ha, hb⟩ := h.2 l
      let g := fun k => c k * (l.map (heckeLetters (p k))).prod
      have hl : HasSum (g ∘ Sum.inl) t := by
        refine hb.congr_fun ?_
        intro j
        by_cases hj : b j = 0 <;> simp [g, c, p, hj]
      have hr : HasSum (g ∘ Sum.inr) (-t) := by
        change HasSum (fun i => -a i * (l.map (heckeLetters ((L) i))).prod) (-t)
        simp only [neg_mul]
        exact ha.neg
      simpa only [add_neg_cancel] using HasSum.sum (f := g) hl hr
  let s := {k | (heckeLetters ∘ p) k = heckeLetters ((L) i₀)}
  have hs : HasSum (s.indicator c) 0 :=
    hasSum_subtype_iff_indicator.mp (hm.fibre (heckeLetters ((L) i₀)))
  have hr : HasSum (s.indicator c ∘ Sum.inr) (-a i₀) := by
    have he : s.indicator c ∘ Sum.inr = fun i => if i = i₀ then -a i else 0 := by
      funext i
      simp only [Function.comp_apply, Set.indicator, Set.mem_ofPred_eq, s, c, p, Sum.elim_inr,
        heckeLetters_injective.eq_iff, kpTraceLinearIndex.injective.eq_iff, Pi.neg_apply]
    rw [he]
    refine (hasSum_ite_eq i₀ (-a i₀)).congr_fun ?_
    intro i
    by_cases hi : i = i₀ <;> simp [hi]
  have hl := (hs.summable.comp_injective Sum.inl_injective).hasSum
  have he := (HasSum.sum (f := s.indicator c) hl hr).unique hs
  rw [← sub_eq_add_neg, sub_eq_zero] at he
  rw [he] at hl
  apply hasSum_subtype_iff_indicator.mpr
  refine hl.congr_fun ?_
  intro j
  by_cases hj : b j = 0
  · simp [Set.indicator, c, hj]
  · simp only [Set.indicator, Set.mem_ofPred_eq, Function.comp_apply, s, c, p, Sum.elim_inl,
      ite_eq_right hj, heckeLetters_injective.eq_iff, kpTraceSatakeFamily.fiber_iff]
    by_cases hju : u j = (L) i₀
    · exact (ite_eq_left hju).trans (ite_eq_left hju).symm
    · exact (ite_eq_right hju).trans (ite_eq_right hju).symm

end Langlands.KazhdanPatterson
