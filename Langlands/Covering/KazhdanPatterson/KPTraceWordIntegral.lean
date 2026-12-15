import Langlands.Covering.KazhdanPatterson.KPTraceInsertionWord

/-! # Integrating words after split and central averaging -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure

variable {Y P M : Type*} [Group Y] [TopologicalSpace Y] [Group P] [TopologicalSpace P]
    [MeasurableSpace P] [Group M] [TopologicalSpace M] [MeasurableSpace (Subgroup.center M)]
    (e : Y ≃ₜ* P × M) (α : Measure P) (c : ℂ) (ρ : Measure (Subgroup.center M))
    (ψ : Subgroup.center M →* ℂˣ) (a : Subgroup.center M → ℂ)

/-- The normalized integral over the split factor followed by a weighted central integral. -/
def kpTraceSplitCut (k : Y → ℂ) : M → ℂ :=
  kpTraceCutoffAverage (Subgroup.center M).subtype ψ ρ a (kpTraceNormalizedSplit e α c k)

variable [T2Space P] [MeasurableMul P] [BorelSpace P] [α.IsHaarMeasure] [SigmaFinite α]
    [IsTopologicalGroup Y] [T2Space Y] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [BorelSpace (Subgroup.center M)]
    [SigmaFinite ρ] [IsFiniteMeasureOnCompacts ρ]
    {ψ : Subgroup.center M →* ℂˣ} {a : Subgroup.center M → ℂ} {Λ : Subgroup (Subgroup.center M)}
    {W : Type*} {X : W → Type*} [∀ w, TopologicalSpace (X w)] [∀ w, MeasurableSpace (X w)]
    [∀ w, T2Space (X w)] [∀ w, BorelSpace (X w)] [∀ w, SecondCountableTopology (X w)]
    (ν : ∀ w, Measure (X w)) [∀ w, SigmaFinite (ν w)] [∀ w, IsFiniteMeasureOnCompacts (ν w)]
    {j : ∀ w, X w → Y} {b : ∀ w, X w → ℂ} {k : Y → ℂ}

theorem kpTraceInsertWord.integral [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [μ.IsHaarMeasure] [SigmaFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (π : Representation ℂ M E) (hn : ∀ m x, ‖π m x‖ = ‖x‖)
    (v : E) (hv : Continuous fun m => π m v)
    (hψ : Continuous ψ) (ha : kpTraceCutoff Λ a)
    (hj : ∀ w, Continuous (j w)) (hb : ∀ w, Continuous (b w)) (hB : ∀ w, HasCompactSupport (b w))
    (hk : Continuous k) (hK : HasCompactSupport k)
    (B : W → E →L[ℂ] E) (hOp : ∀ w y, B w y = ∫ x, b w x • π (e (j w x)).2 y ∂ν w)
    (l : List W) :
    (∫ m, kpTraceSplitCut e α c ρ ψ a (kpTraceInsertWord ν j b l k) m • π m v ∂μ) =
      (l.map B).prod (∫ m, kpTraceSplitCut e α c ρ ψ a k m • π m v ∂μ) := by
  let R : M →* E →L[ℂ] E := {
    toFun m := (π m).mkContinuous 1 (fun x => by rw [one_mul,hn])
    map_one' := by ext1 x; exact LinearMap.congr_fun (map_one π) x
    map_mul' m n := by ext1 x; exact LinearMap.congr_fun (map_mul π m n) x }
  induction l with
  | nil => rfl
  | cons w l ih =>
    let t := kpTraceInsertWord ν j b l k
    have ht := kpTraceInsertWord.test ν hj hb hB hk hK l
    have hs := kpTraceNormalizedSplit_test e α c ht.1 ht.2
    have hc := kpTraceCutoffAverage_compact Λ (Subgroup.center M).subtype ψ ρ
      continuous_subtype_val hψ ha hs.1 hs.2
    have hj' : Continuous fun x => (e (j w x)).2 := (e.continuous.comp (hj w)).snd
    have he : kpTraceSplitCut e α c ρ ψ a (kpTraceInsertWord ν j b (w :: l) k) =
        kpTraceInsert (ν w) (fun x => (e (j w x)).2) (b w) (kpTraceSplitCut e α c ρ ψ a t) := by
      change kpTraceSplitCut e α c ρ ψ a (kpTraceInsert (ν w) (j w) (b w) t) = _
      unfold kpTraceSplitCut t
      rw [kpTraceInsert.split (ν w) e α c (hj w) (hb w) (hB w) ht.1 ht.2,
        kpTraceInsert.cut (ν w) ρ hψ ha.1 ha.2.1 hj' (hb w) (hB w) hs.1]
    rw [he,List.map_cons,List.prod_cons,mul_apply_eq_comp,← ih,hOp]
    exact kpTraceInsert.integral (ν w) μ R v hv hj' (hb w) (hB w) hc.1 hc.2

end Langlands.KazhdanPatterson
