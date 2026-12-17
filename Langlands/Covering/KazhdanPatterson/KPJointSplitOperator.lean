import Langlands.Covering.KazhdanPatterson.KPTraceInsertionWord

/-! # Ordered translations under the normalized split integral -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Analysis
open scoped NNReal

variable {Y P M E : Type*} [Group Y] [TopologicalSpace Y] [Group P] [TopologicalSpace P]
    [MeasurableSpace P] [BorelSpace P] [Group M] [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : Y ≃ₜ* P × M) (α : Measure P) [α.IsHaarMeasure] (c : ℂ)
    (μ : Measure M) [μ.IsHaarMeasure] (π : Representation ℂ M E)
    (hn : ∀ m x, ‖π m x‖ = ‖x‖) (hc : ∀ x, Continuous fun m => π m x)
    {k : Y → ℂ}

/-- Integrate the normalized split average against the isometric second-factor action. -/
def kpTraceSplitOperator (hk : Continuous k) (hK : HasCompactSupport k) : E →L[ℂ] E :=
  let R : M →* E →L[ℂ] E := {
    toFun m := (π m).mkContinuous 1 (fun x => by rw [one_mul,hn])
    map_one' := by ext1 x; exact LinearMap.congr_fun (map_one π) x
    map_mul' m n := by ext1 x; exact LinearMap.congr_fun (map_mul π m n) x }
  let hs := kpTraceNormalizedSplit_test e α c hk hK
  integratedIsometricAction μ R hn (fun x => (hc x).aestronglyMeasurable) _
    (hs.1.integrable_of_hasCompactSupport hs.2)

theorem kpTraceSplitOperator.apply (hk : Continuous k) (hK : HasCompactSupport k) (x : E) :
    kpTraceSplitOperator e α c μ π hn hc hk hK x =
      ∫ m, kpTraceNormalizedSplit e α c k m • π m x ∂μ := rfl

variable [IsTopologicalGroup Y] [IsTopologicalGroup M]

theorem kpTraceSplitOperator.full [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsTopologicalGroup P] [LocallyCompactSpace P]
    [SecondCountableTopology P] (η : Measure Y) [η.IsHaarMeasure]
    (hk : Continuous k) (hK : HasCompactSupport k) (x : E) :
    kpTraceSplitOperator e α c μ π hn hc hk hK x =
      haarScalarFactor ((α.prod μ).map e.symm) η •
        (c⁻¹ • ∫ y, k y • π (e y).2 x ∂η) := by
  rw [apply, kpTraceNormalizedSplit, kpTraceSplitAverage_integral e η α μ (fun y => c⁻¹ * k y)
    (continuous_const.mul hk) hK.mul_left _ (hc x)]
  simp only [mul_smul, integral_smul]

variable [T2Space P] [MeasurableMul P] [SigmaFinite α] [T2Space Y]
    {W : Type*} {X : W → Type*} [∀ w, TopologicalSpace (X w)] [∀ w, MeasurableSpace (X w)]
    [∀ w, T2Space (X w)] [∀ w, BorelSpace (X w)] [∀ w, SecondCountableTopology (X w)]
    (ν : ∀ w, Measure (X w)) [∀ w, SigmaFinite (ν w)] [∀ w, IsFiniteMeasureOnCompacts (ν w)]
    {j : ∀ w, X w → Y} {b : ∀ w, X w → ℂ}

theorem kpTraceInsertWord.split_integral
    (hj : ∀ w, Continuous (j w)) (hb : ∀ w, Continuous (b w)) (hB : ∀ w, HasCompactSupport (b w))
    (hk : Continuous k) (hK : HasCompactSupport k)
    (B : W → E →L[ℂ] E) (hOp : ∀ w y, B w y = ∫ x, b w x • π (e (j w x)).2 y ∂ν w)
    (l : List W) (v : E) :
    (∫ m, kpTraceNormalizedSplit e α c (kpTraceInsertWord ν j b l k) m • π m v ∂μ) =
      (l.map B).prod (kpTraceSplitOperator e α c μ π hn hc hk hK v) := by
  let R : M →* E →L[ℂ] E := {
    toFun m := (π m).mkContinuous 1 (fun x => by rw [one_mul,hn])
    map_one' := by ext1 x; exact LinearMap.congr_fun (map_one π) x
    map_mul' m n := by ext1 x; exact LinearMap.congr_fun (map_mul π m n) x }
  induction l with
  | nil => rfl
  | cons w l ih =>
    have ht := kpTraceInsertWord.test ν hj hb hB hk hK l
    have hs := kpTraceNormalizedSplit_test e α c ht.1 ht.2
    have hj' : Continuous fun x => (e (j w x)).2 := (e.continuous.comp (hj w)).snd
    have he : kpTraceInsertWord ν j b (w :: l) k =
        kpTraceInsert (ν w) (j w) (b w) (kpTraceInsertWord ν j b l k) := rfl
    rw [he, kpTraceInsert.split (ν w) e α c (hj w) (hb w) (hB w) ht.1 ht.2,
      List.map_cons,List.prod_cons,mul_apply_eq_comp,← ih,hOp]
    exact kpTraceInsert.integral (ν w) μ R v (hc v) hj' (hb w) (hB w) hs.1 hs.2

end Langlands.KazhdanPatterson
