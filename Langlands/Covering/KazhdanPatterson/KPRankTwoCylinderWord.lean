import Langlands.Covering.KazhdanPatterson.KPRankTwoCylinderFourier
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineTrace
import Langlands.Covering.KazhdanPatterson.KPRankTwoTameWords

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory
open scoped CompactlySupported ComplexConjugate
namespace Langlands.KazhdanPatterson.RankTwoMoments
open KPTraceCoverData

variable {W : Type}
local notation "Letters" => List (W × Fin 3 × Bool)
local notation "Words" => List (W × ℕ × ℤ)

/-- A scalar recurrence on the three standard letters evaluates all mixed words. -/
theorem tameScale_mul_of_letters (q : W → ℕ) (z : W → Pair) (F : Letters → ℂ)
    (ht : ∀ w l, (Real.sqrt (q w) : ℂ)⁻¹ * F ((w,1,false) :: l) = trace (z w) * F l)
    (hd : ∀ w l, F ((w,2,false) :: l) = det (z w) * F l)
    (hi : ∀ w l, F ((w,2,true) :: l) = (det (z w))⁻¹ * F l) (l : Words) :
    tameScale q l * F (tameLetters l) = word l z * F [] := by
  have hr (w : W) (m : ℕ) (u : Letters) :
      ((Real.sqrt (q w) : ℂ)⁻¹)^m * F (List.replicate m (w,1,false) ++ u) =
        trace (z w)^m * F u := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ,List.cons_append,pow_succ,mul_assoc,ht,pow_succ',mul_assoc (trace (z w)),← ih]
      ring
  have hk (w : W) (k : ℤ) (u : Letters) :
      F (List.replicate k.natAbs (w,2,decide (k < 0)) ++ u) = det (z w)^k * F u := by
    have hp (d : Bool) (a : ℂ) (ha : ∀ r, F ((w,2,d) :: r) = a * F r) (m : ℕ) :
        F (List.replicate m (w,2,d) ++ u) = a^m * F u := by
      induction m with
      | zero => simp
      | succ m ih => rw [List.replicate_succ,List.cons_append,ha,ih,pow_succ',mul_assoc]
    cases k with
    | ofNat m =>
      rw [decide_eq_false (show ¬ Int.ofNat m < 0 from not_lt.mpr (Nat.cast_nonneg m))]
      simpa using hp false _ (hd w) m
    | negSucc m => simpa [zpow_negSucc] using hp true _ (hi w) (m+1)
  induction l with
  | nil => simp [tameScale,tameLetters,word]
  | cons a l ih =>
    rcases a with ⟨w,m,k⟩
    change (((Real.sqrt (q w) : ℂ)⁻¹)^m * tameScale q l) *
      F ((List.replicate m (w,1,false) ++ List.replicate k.natAbs (w,2,decide (k < 0))) ++
        tameLetters l) = (trace (z w)^m * det (z w)^k * word l z) * F []
    rw [List.append_assoc,mul_comm _ (tameScale q l),mul_assoc,hr,hk,mul_assoc _ (word l z),← ih]
    ring

variable {G : Type} [CommGroup G] [TopologicalSpace G]
local notation "D" => PontryaginDual G
local notation "E" => C_c(ℝ × G, ℂ)

/-- The two character values for opposite changes of height. -/
def splitCylinderPair (r : ℝ) (a b : G) (χ : D) (s : ℝ) : Pair :=
  ![Circle.toUnits (splitCylinderPhase χ s r a), Circle.toUnits (splitCylinderPhase χ s (-r) b)]

theorem unitaryLine_splitCylinderPair {r : ℝ} (hr : r ≠ 0) (a b : G) (χ : D) :
    UnitaryLine (splitCylinderPair r a b χ) := by
  refine UnitaryLine.of_twists (ω := 2 * Real.pi * r) (Circle.norm_coe (χ a))
    (Circle.norm_coe (χ b)) (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hr) (fun s => ?_)
  change (splitCylinderPhase χ s r a : ℂ) = _ ∧ (splitCylinderPhase χ s (-r) b : ℂ) = _
  simp only [splitCylinderPhase,Circle.coe_mul,Real.fourierChar_apply,neg_mul,mul_neg,
    Complex.ofReal_neg,mul_assoc,and_self]

theorem det_splitCylinderPair (r : ℝ) (a b : G) (χ : D) (s : ℝ) :
    det (splitCylinderPair r a b χ s) = (χ (a*b) : ℂ) := by
  change (splitCylinderPhase χ s r a : ℂ) * (splitCylinderPhase χ s (-r) b : ℂ) = _
  rw [← Circle.coe_mul,← splitCylinderPhase_mul,add_neg_cancel]
  simp [splitCylinderPhase]

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The normalized trace acts by the sum of two translations. The determinant
and its inverse translate by the product and its inverse at constant height. -/
structure SplitCylinderAction (q : W → ℕ) (r : W → ℝ) (a b : W → G)
    (f : Letters → E) : Prop where
  trace : ∀ w l, (Real.sqrt (q w) : ℂ)⁻¹ • f ((w,1,false) :: l) =
    splitCylinderTranslate (r w) (a w) (f l) + splitCylinderTranslate (-r w) (b w) (f l)
  det : ∀ w l, f ((w,2,false) :: l) = splitCylinderTranslate 0 (a w*b w) (f l)
  invDet : ∀ w l, f ((w,2,true) :: l) = splitCylinderTranslate 0 (a w*b w)⁻¹ (f l)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {q : W → ℕ} {r : W → ℝ} {a b : W → G} {f : List (W × Fin 3 × Bool) → C_c(ℝ × G, ℂ)}

theorem SplitCylinderAction.fourier (h : SplitCylinderAction q r a b f) (χ : D) (s : ℝ) (l : Words) :
    tameScale q l * splitCylinderFourier μ (f (tameLetters l)) χ s =
      word l (fun w => splitCylinderPair (r w) (a w) (b w) χ s) * splitCylinderFourier μ (f []) χ s := by
  let L := splitCylinderFourierMap μ χ s
  refine tameScale_mul_of_letters q _ (fun u => L (f u)) ?_ ?_ ?_ l
  · intro w u
    have he := congrArg L (h.trace w u)
    simp only [L,map_smul,smul_eq_mul,map_add,splitCylinderFourierMap_translate] at he
    rw [RankTwoMoments.trace,add_mul]
    exact he
  · intro w u
    rw [h.det,det_splitCylinderPair]
    simp [L,splitCylinderFourierMap_translate,splitCylinderPhase]
  · intro w u
    rw [h.invDet,det_splitCylinderPair]
    simp [L,splitCylinderFourierMap_translate,splitCylinderPhase]

variable [T2Space G] [SecondCountableTopology G] [IsProbabilityMeasure μ]

/-- A single absolutely summable family of line densities works for every word. -/
theorem SplitCylinderAction.lineTrace (h : SplitCylinderAction q r a b f) (hr : ∀ w, r w ≠ 0)
    (g : E) : LineTrace (fun l => tameScale q l *
      ∫ t, ∫ x, f (tameLetters l) (t,x) * conj (g (t,x)) ∂μ) := by
  let v := fun (χ : D) (s : ℝ) w => splitCylinderPair (r w) (a w) (b w) χ s
  let d := fun (χ : D) (s : ℝ) => splitCylinderFourier μ (f []) χ s * conj (splitCylinderFourier μ g χ s)
  refine ⟨D,v,d,fun χ w => unitaryLine_splitCylinderPair (hr w) _ _ χ,
    splitCylinderFourier_integrable μ (f []).continuous (f []).hasCompactSupport g.continuous g.hasCompactSupport,
    summable_splitCylinderFourier μ (f []).continuous (f []).hasCompactSupport g.continuous g.hasCompactSupport,
    fun l => ?_⟩
  refine ((hasSum_splitCylinderFourier μ (f (tameLetters l)).continuous (f (tameLetters l)).hasCompactSupport
    g.continuous g.hasCompactSupport).mul_left (tameScale q l)).congr_fun fun χ => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  dsimp only [d,v]
  rw [← mul_assoc,← h.fourier μ χ s l,mul_assoc]
  rfl

end Langlands.KazhdanPatterson.RankTwoMoments
