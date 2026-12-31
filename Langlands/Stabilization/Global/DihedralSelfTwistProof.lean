import Langlands.Stabilization.Global.DihedralSelfTwist
import Langlands.Analysis.OperatorTraceProof

/-! # Restriction of a real general linear action with a sign grading -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical MatrixGroups
open Langlands.Global Langlands.Endoscopy.EllipticSL2 Langlands.Analysis.OperatorIdeals
open MeasureTheory

namespace Langlands.Stabilization.Global
universe k z
namespace Dihedral.SelfTwist

private def j : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 0; 0, 1] (by norm_num [Matrix.det_fin_two])

private theorem negative : j.val.det < 0 := by
  change Matrix.det (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) < 0
  norm_num [Matrix.det_fin_two]

private theorem j_square : j * j = 1 := by
  apply Units.ext
  change (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![-1, 0; 0, 1] = 1
  ext i l
  fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem conjugate (x : SL(2, ℝ)) :
    j * Matrix.SpecialLinearGroup.toGL x = Matrix.SpecialLinearGroup.toGL (dilate (-1) x) * j := by
  apply Units.ext
  change !![-1, 0; 0, 1] * x.val = (dilate (-1) x).val * !![-1, 0; 0, 1]
  ext i l
  fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two, dilate_val]

section Grading
variable {B : Type k} (V : B → Type z) [∀ b, NormedAddCommGroup (V b)]
  [∀ b, NormedSpace ℂ (V b)] (s : B → ℂ) (U : (∀ b, V b) →L[ℂ] (∀ b, V b))
  (anti : ∀ h b, U (fun i => s i • h i) b = (-s b) • U h b)
  (inv : Function.Involutive U)

private def block (a b : B) : V a →L[ℂ] V b :=
  (ContinuousLinearMap.proj b).comp (U.comp (ContinuousLinearMap.single ℂ V a))

include anti in
private theorem support (a b : B) (x : V a) (hn : U (Pi.single a x) b ≠ 0) : s b = -s a := by
  have he : (fun i => s i • (Pi.single a x : ∀ i, V i) i) = s a • (Pi.single a x : ∀ i, V i) := by
    funext i
    by_cases h : i = a
    · subst i
      rfl
    · simp [Pi.single_eq_of_ne h]
  have h := anti (Pi.single a x) b
  rw [he, map_smul, Pi.smul_apply] at h
  exact neg_eq_iff_eq_neg.mp (smul_left_injective ℂ hn h).symm

include anti inv in
private theorem opposite (hn : ∀ b, Nontrivial (V b)) (a : B) : ∃ b, s b = -s a := by
  let := hn a
  obtain ⟨x, hx⟩ := exists_ne (0 : V a)
  have h : U (Pi.single a x) ≠ 0 := by
    intro he
    have he' := inv.injective (he.trans (map_zero U).symm)
    exact hx (by simpa using congrFun he' a)
  obtain ⟨b,hb⟩ := Function.ne_iff.mp h
  exact ⟨b, support V s U anti a b x hb⟩

include anti in
private theorem oneBlock (inj : Function.Injective s) (a b : B) (hs : s b = -s a) (x : V a) :
    Pi.single b (block V U a b x) = U (Pi.single a x) := by
  funext i
  by_cases h : i = b
  · subst i
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne h]
    exact Eq.symm (by_contradiction fun hn => h (inj ((support V s U anti a i x hn).trans hs.symm)))

include anti inv in
private theorem inverseBlock (inj : Function.Injective s) (a b : B) (hs : s b = -s a) :
    Function.LeftInverse (block V U b a) (block V U a b) := by
  intro x
  change U (Pi.single b (block V U a b x)) a = x
  rw [oneBlock V s U anti inj a b hs, inv, Pi.single_eq_same]

end Grading

section Local
variable {H : Type} [Group H] [TopologicalSpace H] (α : H ≃ₜ* SL(2, ℝ))

private def r : H ≃ₜ* H := (α.trans (dilateEquiv (-1))).trans α.symm

variable [IsTopologicalGroup H]

private theorem preserves (M : HaarData H) : by
    let := M.measurable
    exact MeasurePreserving (r α) M.vol M.vol := by
  let := M.measurable
  let := M.borel
  let := M.haar
  let := borel (SL(2, ℝ))
  let : BorelSpace (SL(2, ℝ)) := ⟨rfl⟩
  have := α.isHaarMeasure_map M.vol
  have hd := (dilate_preserving (M.vol.map α) (-1)).map_eq
  refine ⟨(r α).continuous.measurable, ?_⟩
  change M.vol.map (α.symm ∘ dilate (-1) ∘ α) = M.vol
  have hf := (dilate_continuous (-1 : ℝˣ)).measurable
  have ha : Measurable α := α.continuous.measurable
  have hb : Measurable α.symm := α.symm.continuous.measurable
  rw [← Measure.map_map hb (hf.comp ha), ← Measure.map_map hf ha, hd,
    Measure.map_map hb ha, show α.symm ∘ α = id from funext α.symm_apply_apply, Measure.map_id]

private theorem operator {M : HaarData H} {Q : Submodule ℂ (H → ℂ)}
    (T W : TestAction.{z} M Q) (E : T.V ≃L[ℂ] W.V)
    (he : ∀ x y, E (T.π (r α x) y) = W.π x (E y))
    (p q : Q) (hq : ∀ x, q.val x = p.val (r α x)) :
    W.act q = (E.toContinuousLinearMap.comp (T.act p)).comp E.symm.toContinuousLinearMap := by
  let := M.measurable
  let := M.borel
  ext u
  change W.act q u = E.toContinuousLinearMap (T.act p (E.symm u))
  rw [W.integrated, T.integrated, ← E.toContinuousLinearMap.integral_comp_comm (T.integrable p _),
    ← (preserves α M).integral_comp (r α).toHomeomorph.measurableEmbedding
      (fun x => E.toContinuousLinearMap (p.val x • T.π x (E.symm u)))]
  apply integral_congr_ae
  filter_upwards with x
  change q.val x • W.π x u = E (p.val (r α x) • T.π (r α x) (E.symm u))
  rw [map_smul, he, E.apply_symm_apply, hq]

end Local

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f)
  (v : R.places) (α : PlaceGroupPoints F X.G v.val ≃ₜ* SL(2, ℝ))

private theorem intertwines
    (ρ : GL (Fin 2) ℝ →* ((∀ b, (R.rep v b).V) →L[ℂ] (∀ b, (R.rep v b).V)))
    (hρ : ∀ x h b, ρ (Matrix.SpecialLinearGroup.toGL (α x)) h b = (R.rep v b).π x (h b))
    (a b : R.label v) (x : PlaceGroupPoints F X.G v.val) (y : (R.rep v a).V) :
    block (fun i => (R.rep v i).V) (ρ j) a b ((R.rep v a).π (r α x) y) =
      (R.rep v b).π x (block (fun i => (R.rep v i).V) (ρ j) a b y) := by
  have he : j * Matrix.SpecialLinearGroup.toGL (α (r α x)) =
      Matrix.SpecialLinearGroup.toGL (α x) * j := by
    rw [conjugate]
    change Matrix.SpecialLinearGroup.toGL (dilate (-1) (α (α.symm (dilate (-1) (α x))))) * j = _
    rw [α.apply_symm_apply]
    have h : dilate (-1) (dilate (-1) (α x)) = α x := by
      simpa only [inv_neg, inv_one] using dilate_cancel (-1) (α x)
    rw [h]
  have hsingle : Pi.single a ((R.rep v a).π (r α x) y) =
      ρ (Matrix.SpecialLinearGroup.toGL (α (r α x))) (Pi.single a y) := by
    funext i
    rw [hρ]
    by_cases h : i = a
    · subst i
      simp
    · simp [Pi.single_eq_of_ne h]
  change ρ j (Pi.single a ((R.rep v a).π (r α x) y)) b = (R.rep v b).π x (ρ j (Pi.single a y) b)
  rw [hsingle, ← mul_apply_eq_comp, ← map_mul, he, map_mul,
    mul_apply_eq_comp, hρ]

private theorem relabel_involution (τ : Equiv.Perm (R.label v)) (ht : Function.Involutive τ) :
    Function.Involutive (R.relabel v τ) := by
  intro a
  unfold PacketTest.relabel
  rw [Function.update_self, ht, Function.update_idem, Function.update_eq_self]

private theorem sign (τ : Equiv.Perm (R.label v)) (hs : ∀ i, R.sign v (τ i) = -R.sign v i)
    (a : R.Labels) : R.globalSign (R.relabel v τ a) = -R.globalSign a ∧
      R.multiplicity (R.relabel v τ a) + R.multiplicity a = 1 := by
  have hp : R.globalSign (R.relabel v τ a) = -R.globalSign a := by
    unfold PacketTest.globalSign PacketTest.relabel
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self, hs, neg_mul]
    apply congrArg Neg.neg
    refine Eq.trans ?_ (Finset.mul_prod_erase _ _ (Finset.mem_univ v))
    congr 1
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  refine ⟨hp, ?_⟩
  have h : R.globalSign a ^ 2 = 1 := by
    unfold PacketTest.globalSign
    rw [← Finset.prod_pow]
    simp [R.square]
  change (if R.globalSign (R.relabel v τ a) = 1 then 1 else 0) +
    (if R.globalSign a = 1 then 1 else 0) = 1
  rw [hp]
  rcases sq_eq_one_iff.mp h with h | h <;> rw [h] <;> norm_num

private theorem trace (τ : Equiv.Perm (R.label v)) (q : X.D.localTests R.σ v.val)
    (h : ∀ b, ∃ E : (R.rep v (τ b)).V ≃L[ℂ] (R.rep v b).V,
      (R.rep v b).act q = (E.toContinuousLinearMap.comp
        ((R.rep v (τ b)).act (R.test v))).comp E.symm.toContinuousLinearMap)
    (a : R.Labels) :
    R.productTrace a (Function.update R.test v q) = R.productTrace (R.relabel v τ a) R.test := by
  unfold PacketTest.productTrace PacketTest.relabel
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i = v
  · subst i
    obtain ⟨E,hE⟩ := h (a v)
    have hid : E.symm.toContinuousLinearMap.comp E.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ (R.rep v (τ (a v))).V := ContinuousLinearMap.ext fun x => E.symm_apply_apply x
    unfold PacketTest.localTrace
    rw [Function.update_self, Function.update_self, hE, (operatorTraceCyclicity _ _ _ _ _
      ((R.rep v (τ (a v))).traceClass (R.test v))).2.2, hid, ContinuousLinearMap.comp_id]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

end Dihedral.SelfTwist
open Dihedral.SelfTwist

set_option maxHeartbeats 800000 in
theorem dihedralSelfTwist : DihedralSelfTwistStatement.{k,z} := by
  intro F _ _ X S f R v α hr
  obtain ⟨inj,ρ,hρ,hneg⟩ := hr
  let V := fun b => (R.rep v b).V
  have anti := hneg j negative
  have inv : Function.Involutive (ρ j) := by
    intro h
    rw [← mul_apply_eq_comp, ← map_mul, j_square, map_one]
    rfl
  choose t ht using opposite V (R.sign v) (ρ j) anti inv (fun b => (R.irreducible v b).1)
  have hi : Function.Involutive t := fun b => inj (by rw [ht, ht, neg_neg])
  let τ : Equiv.Perm (R.label v) := ⟨t, t, hi, hi⟩
  refine ⟨τ, hi, ht, relabel_involution R v τ hi, sign R v τ ht, ?_⟩
  intro q hq
  have h (b : R.label v) : ∃ E : (R.rep v (τ b)).V ≃L[ℂ] (R.rep v b).V,
      (R.rep v b).act q = (E.toContinuousLinearMap.comp
        ((R.rep v (τ b)).act (R.test v))).comp E.symm.toContinuousLinearMap := by
    have hl := inverseBlock V (R.sign v) (ρ j) anti inv inj (t b) b (by rw [ht, neg_neg])
    have hr := inverseBlock V (R.sign v) (ρ j) anti inv inj b (t b) (ht b)
    let E := ContinuousLinearEquiv.equivOfInverse _ _ hl hr
    exact ⟨E, operator α (R.rep v (τ b)) (R.rep v b) E
      (intertwines R v α ρ hρ (τ b) b) (R.test v) q hq⟩
  exact ⟨⟨τ, fun b => ⟨ht b, h b⟩⟩, Dihedral.SelfTwist.trace R v τ q h⟩

end Langlands.Stabilization.Global
