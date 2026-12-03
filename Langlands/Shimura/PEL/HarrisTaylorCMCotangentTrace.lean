import Langlands.Algebra.EtaleGraphIdempotent
import Langlands.Algebra.RosatiSymmetricCorner
import Langlands.Global.Arithmetic.CMSubfield
import Langlands.Shimura.PEL.HarrisTaylorLieCondition
import Mathlib.RingTheory.Unramified.Field

/-! # The contributing pair for the Harris–Taylor central trace -/

noncomputable section

open Module LinearMap NumberField _root_.Algebra
open scoped TensorProduct
open _root_.Algebra.TensorProduct Langlands.Algebra.RosatiSymmetric
open Langlands.Global.CMRealization

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.HarrisTaylor

section Graph

variable {K T T' : Type*} [Field K] [CommRing T] [CommRing T'] [Algebra K T] [Algebra K T']

private def IsGraph (ev : T →ₐ[K] K) (e : T) : Prop :=
  ev e = 1 ∧ ∀ x, x * e = ev x • e

private theorem IsGraph.idempotent {ev : T →ₐ[K] K} {e : T} (h : IsGraph ev e) :
    IsIdempotentElem e := by
  change e * e = e
  rw [h.2 e, h.1, one_smul]

private theorem IsGraph.trace {ev : T →ₐ[K] K} {e : T} [Module.Finite K T]
    (h : IsGraph ev e) : _root_.Algebra.trace K T e = 1 := by
  have hm : _root_.Algebra.lmul K T e = ev.toLinearMap.smulRight e := by
    ext x
    exact (mul_comm e x).trans (h.2 x)
  rw [_root_.Algebra.trace_apply, hm, LinearMap.trace_smulRight]
  exact h.1

private theorem IsGraph.conj {ev : T →ₐ[K] K} {e : T} (h : IsGraph ev e)
    (c : T →ₐ[K] T) (hc : Function.Involutive c) : IsGraph (ev.comp c) (c e) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [AlgHom.comp_apply, hc e]
    exact h.1
  · have hx := congrArg c (h.2 (c x))
    simpa only [map_mul, hc x, map_smul, AlgHom.comp_apply] using hx

private theorem IsGraph.map {ev : T →ₐ[K] K} {ev' : T' →ₐ[K] K} {e : T}
    (h : IsGraph ev e) (r : T →ₐ[K] T') (hr : Function.Surjective r)
    (hev : ∀ x, ev' (r x) = ev x) : IsGraph ev' (r e) := by
  refine ⟨(hev e).trans h.1, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := hr y
  rw [← map_mul, h.2 x, map_smul, hev]

private theorem IsGraph.other_eval_zero {ev ev' : T →ₐ[K] K} {e : T}
    (h : IsGraph ev' e) {x : T} (hx : ev x ≠ ev' x) : ev e = 0 := by
  have hmul := congrArg ev (h.2 x)
  rw [map_mul, map_smul, smul_eq_mul] at hmul
  have hz : (ev x - ev' x) * ev e = 0 := by rw [sub_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hx)

end Graph

section Tensor

variable {R K M : Type*} [Field R] [Field K] [Field M]
  [Algebra R K] [Algebra R M] [Algebra M K] [IsScalarTower R M K]

private def tensorEval : K ⊗[R] M →ₐ[K] K :=
  lift (AlgHom.id K K) ((_root_.Algebra.ofId M K).restrictScalars R) fun _ _ => Commute.all _ _

private theorem tensorEval_tmul (k : K) (m : M) :
    tensorEval (R := R) (k ⊗ₜ[R] m) = k * algebraMap M K m := rfl

private theorem exists_tensorGraph [Module.Finite R M] [Algebra.IsSeparable R M] :
    ∃ e : K ⊗[R] M, IsGraph tensorEval e := by
  let φ : M →ₐ[R] K := (_root_.Algebra.ofId M K).restrictScalars R
  have : Algebra.FormallyUnramified R M := _root_.Algebra.FormallyUnramified.of_isSeparable R M
  obtain ⟨d, hd⟩ := Langlands.Algebra.GraphIdempotent.exists_isGraphIdempotent φ
  let sw := _root_.Algebra.TensorProduct.comm R M K
  have hsw (z : M ⊗[R] K) :
      tensorEval (sw z) = Langlands.Algebra.GraphIdempotent.graphMul φ z := by
    induction z using TensorProduct.inductionOn with
    | tmul m k =>
      change k * algebraMap M K m = algebraMap M K m * k
      exact mul_comm _ _
    | add z w hz hw => simp only [map_add, hz, hw]
  refine ⟨sw d, (hsw d).trans hd.graphMul_eq_one, ?_⟩
  intro x
  obtain ⟨z, rfl⟩ := sw.surjective x
  rw [← map_mul, hd.mul_eq, map_mul, hsw]
  dsimp only [sw]
  rw [_root_.Algebra.TensorProduct.comm_tmul, _root_.Algebra.smul_def]
  rfl

omit [Algebra M K] [IsScalarTower R M K] in
private theorem algebraTrace_tmul [Module.Finite R M] (k : K) (a : M) :
    _root_.Algebra.trace K (K ⊗[R] M) (k ⊗ₜ[R] a) =
      k * algebraMap R K (_root_.Algebra.trace R M a) := by
  have h : _root_.Algebra.lmul K (K ⊗[R] M) (1 ⊗ₜ[R] a) =
      (_root_.Algebra.lmul R M a).baseChange K := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r y
    change (1 ⊗ₜ[R] a) * (r ⊗ₜ[R] y) = _
    rw [tmul_mul_tmul, one_mul, LinearMap.baseChange_tmul]
    rfl
  have hsm : k ⊗ₜ[R] a = k • ((1 : K) ⊗ₜ[R] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hsm, map_smul, smul_eq_mul, _root_.Algebra.trace_apply, h, LinearMap.trace_baseChange]
  rfl

end Tensor

section CM

variable {K L F : Type} [Field K] [CharZero K]
  [Field L] [NumberField L] [IsCMField L]
  [Field F] [NumberField F] [IsCMField F]
  [Algebra L F] [Algebra F K] [Algebra L K] [IsScalarTower L F K]
  [IsScalarTower ℚ F K] [IsScalarTower ℚ L K]

private def tensorConj (M : Type) [Field M] [NumberField M] [IsCMField M] :
    K ⊗[ℚ] M →ₐ[K] K ⊗[ℚ] M :=
  _root_.Algebra.TensorProduct.map (AlgHom.id K K) (conjQ M).toAlgHom

private theorem tensorConj_tmul (M : Type) [Field M] [NumberField M] [IsCMField M]
    (k : K) (a : M) : tensorConj M (k ⊗ₜ[ℚ] a) = k ⊗ₜ[ℚ] conjQ M a := rfl

private theorem tensorConj_involutive (M : Type) [Field M] [NumberField M] [IsCMField M] :
    Function.Involutive (tensorConj (K := K) M) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul k a => rw [tensorConj_tmul, tensorConj_tmul, conjQ_conjQ]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem trace_conj (a : F) :
    _root_.Algebra.trace L F (conjQ F a) = conjQ L (_root_.Algebra.trace L F a) := by
  have h := _root_.Algebra.trace_eq_of_equiv_equiv (conjQ L).toRingEquiv (conjQ F).toRingEquiv
    (RingHom.ext fun x => algebraMap_complexConj x) a
  change _root_.Algebra.trace L F ((conjQ F).toRingEquiv a) =
    (conjQ L).toRingEquiv (_root_.Algebra.trace L F a)
  simpa only [RingEquiv.apply_symm_apply] using (congrArg (conjQ L).toRingEquiv h).symm

private theorem quadratic_graph_partition [IsQuadraticExtension ℚ L] {s : K ⊗[ℚ] L}
    (hs : IsGraph tensorEval s) : s + tensorConj L s = 1 := by
  let c : K ⊗[ℚ] L →ₐ[K] K ⊗[ℚ] L := tensorConj L
  have hcs := hs.conj c (tensorConj_involutive L)
  obtain ⟨a, ha⟩ : ∃ a : L, a ≠ conjQ L a := by
    by_contra! h
    apply IsCMField.complexConj_ne_one L
    ext a
    exact (h a).symm
  have hsep : tensorEval ((1 : K) ⊗ₜ[ℚ] a) ≠ (tensorEval.comp c) (1 ⊗ₜ[ℚ] a) := by
    simpa only [AlgHom.comp_apply, c, tensorConj_tmul, tensorEval_tmul, one_mul] using
      fun h => ha ((algebraMap L K).injective h)
  have hzero : (tensorEval : K ⊗[ℚ] L →ₐ[K] K) (c s) = 0 :=
    hcs.other_eval_zero hsep
  have horth : c s * s = 0 := by rw [hs.2 (c s), hzero, zero_smul]
  have hp : IsIdempotentElem (1 - (s + c s)) :=
    (hs.idempotent.add hcs.idempotent (by rw [mul_comm s, horth, add_zero])).one_sub
  have hd : finrank K (K ⊗[ℚ] L) = 2 := by
    rw [finrank_baseChange, IsQuadraticExtension.finrank_eq_two]
  have ht : _root_.Algebra.trace K (K ⊗[ℚ] L) (1 - (s + c s)) = 0 := by
    rw [map_sub, map_add, hs.trace, hcs.trace, ← map_one (algebraMap K (K ⊗[ℚ] L)),
      _root_.Algebra.trace_algebraMap, hd]
    norm_num
  have h := (hp.map (_root_.Algebra.lmul K (K ⊗[ℚ] L))).eq_zero_of_trace_eq_zero ht
  have hx := LinearMap.congr_fun h (1 : K ⊗[ℚ] L)
  change (1 - (s + c s)) * 1 = 0 at hx
  rw [mul_one] at hx
  exact (sub_eq_zero.mp hx).symm

omit [IsScalarTower ℚ F K] [IsScalarTower ℚ L K] in
private theorem map_lieTraceValue (n : ℕ) (a : F) :
    algebraMap F K (lieTraceValue L F n a) =
      (n : K) ^ 2 * algebraMap L K (_root_.Algebra.trace L F (conjQ F a)) +
        (n : K) * algebraMap F K a - (n : K) * algebraMap F K (conjQ F a) := by
  have hscaled : _root_.Algebra.trace L F ((n : F) ^ 2 * a) =
      (n : L) ^ 2 * _root_.Algebra.trace L F a := by
    rw [← map_natCast (algebraMap L F), ← map_pow, ← _root_.Algebra.smul_def, map_smul,
      smul_eq_mul]
  simp only [lieTraceValue, hscaled, ← conjQ_apply, map_add, map_sub, map_mul, map_pow,
    map_natCast, ← IsScalarTower.algebraMap_apply L F K, trace_conj]

variable {A V : Type} [Ring A] [Algebra F A] [StarRing A]
  [Module.Finite F A] [_root_.Algebra.IsCentral F A] [IsSimpleRing A]
  [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- The distinguished central character and its conjugate contribute the entire
Rosati-symmetric rank for the normalized Harris–Taylor trace. -/
theorem finrank_cotangent_of_harris_trace [IsQuadraticExtension ℚ L]
    (ρ : A →+* End K V) {n : ℕ} (hn : 0 < n) (hA : finrank F A = n * n)
    (hstar : ∀ a : F, star (algebraMap F A a) = algebraMap F A (conjQ F a))
    (htrace : ∀ a : F, LinearMap.trace K V (ρ (algebraMap F A a)) =
      algebraMap F K (lieTraceValue L F n a)) :
    finrank K (Cotangent ρ) = n - 1 := by
  let c : K ⊗[ℚ] F →ₐ[K] K ⊗[ℚ] F := tensorConj F
  let ev : K ⊗[ℚ] F →ₐ[K] K := tensorEval
  let j : K ⊗[ℚ] L →ₐ[K] K ⊗[ℚ] F :=
    _root_.Algebra.TensorProduct.map (AlgHom.id K K)
      ((_root_.Algebra.ofId L F).restrictScalars ℚ)
  let r : K ⊗[ℚ] F →ₐ[K] K ⊗[L] F := mapOfCompatibleSMul L ℚ K K F
  have hjc (x : K ⊗[ℚ] L) : j (tensorConj L x) = c (j x) := by
    induction x using TensorProduct.inductionOn with
    | tmul k a =>
      change k ⊗ₜ[ℚ] algebraMap L F (IsCMField.complexConj L a) =
        k ⊗ₜ[ℚ] conjQ F (algebraMap L F a)
      rw [algebraMap_complexConj]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hej (x : K ⊗[ℚ] L) : ev (j x) = tensorEval x := by
    induction x using TensorProduct.inductionOn with
    | tmul k a =>
      change k * algebraMap F K (algebraMap L F a) = k * algebraMap L K a
      rw [IsScalarTower.algebraMap_apply L F K]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hrj (x : K ⊗[ℚ] L) : r (j x) = algebraMap K (K ⊗[L] F) (tensorEval x) := by
    induction x using TensorProduct.inductionOn with
    | tmul k a =>
      change k ⊗ₜ[L] algebraMap L F a = (k * algebraMap L K a) ⊗ₜ[L] (1 : F)
      rw [_root_.Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
      change (a • k) ⊗ₜ[L] (1 : F) = _
      rw [_root_.Algebra.smul_def a k, mul_comm (algebraMap L K a)]
    | add x y hx hy => simp only [map_add, hx, hy]
  have her (x : K ⊗[ℚ] F) :
      (tensorEval : K ⊗[L] F →ₐ[K] K) (r x) = ev x := by
    induction x using TensorProduct.inductionOn with
    | tmul k a => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨s₀, hs₀⟩ := exists_tensorGraph (R := ℚ) (K := K) (M := L)
  obtain ⟨e, he⟩ : ∃ e, IsGraph ev e := exists_tensorGraph
  let s := j s₀
  have hcs : s + c s = 1 := by
    simpa only [map_add, map_one, hjc] using congrArg j (quadratic_graph_partition hs₀)
  have hes : ev s = 1 := (hej s₀).trans hs₀.1
  have hrs : r s = 1 := by rw [show s = j s₀ from rfl, hrj, hs₀.1, map_one]
  have hecs : ev (c s) = 0 := by
    have h := congrArg ev hcs
    rw [map_add, map_one, hes] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hrcs : r (c s) = 0 := by
    have h := congrArg r hcs
    rw [map_add, map_one, hrs] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hse : s * e = e := by rw [he.2 s, hes, one_smul]
  have hcse : c s * c e = c e := by rw [← map_mul, hse]
  have hece : ev (c e) = 0 := by
    rw [← hcse, map_mul, hecs, zero_mul]
  have hrce : r (c e) = 0 := by
    rw [← hcse, map_mul, hrcs, zero_mul]
  have hre : _root_.Algebra.trace K (K ⊗[L] F) (r e) = 1 :=
    (he.map r (mapOfCompatibleSMul_surjective L ℚ K K F) her).trace
  have hce := he.conj c (tensorConj_involutive F)
  let : Algebra ℚ (End K V) := _root_.Algebra.compHom _ (algebraMap ℚ K)
  let : IsScalarTower ℚ K (End K V) :=
    IsScalarTower.of_algebraMap_eq (R := ℚ) (S := K) (A := End K V) fun _ => rfl
  let R : K ⊗[ℚ] F →ₐ[K] End K V :=
    lift (_root_.Algebra.ofId K (End K V))
      (ρ.comp (algebraMap F A)).toRatAlgHom
      (fun k a => _root_.Algebra.commutes k (ρ (algebraMap F A a)))
  have hRtmul (k : K) (a : F) : R (k ⊗ₜ[ℚ] a) = k • ρ (algebraMap F A a) := by
    change algebraMap K (End K V) k * ρ (algebraMap F A a) = _
    rw [_root_.Algebra.smul_def]
  have hR_one_tmul (a : F) : R (1 ⊗ₜ[ℚ] a) = ρ (algebraMap F A a) := by
    rw [hRtmul, one_smul]
  have ht (x : K ⊗[ℚ] F) : LinearMap.trace K V (R x) =
      (n : K) ^ 2 * _root_.Algebra.trace K (K ⊗[L] F) (r (c x)) +
        (n : K) * ev x - (n : K) * ev (c x) := by
    induction x using TensorProduct.inductionOn with
    | tmul k a =>
      have hrc : r (c (k ⊗ₜ[ℚ] a)) = k ⊗ₜ[L] conjQ F a := rfl
      have hec : ev (c (k ⊗ₜ[ℚ] a)) = k * algebraMap F K (conjQ F a) := rfl
      rw [hRtmul, map_smul, smul_eq_mul, htrace, map_lieTraceValue, hrc, algebraTrace_tmul, hec]
      change _ = _ + (n : K) * (k * algebraMap F K a) - _
      ring
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      ring
  have hte : LinearMap.trace K V (R e) = n := by
    rw [ht, he.1, hece, hrce, map_zero]
    ring
  have hts : LinearMap.trace K V (R s) = n := by
    rw [ht, hes, hecs, hrcs, map_zero]
    ring
  have htce : LinearMap.trace K V (R (c e)) = (n : K) * ((n - 1 : ℕ) : K) := by
    rw [ht, tensorConj_involutive F e, hre, he.1, hece, Nat.cast_sub hn]
    push_cast
    ring
  have hRs : R s = R e := by
    have hs : IsIdempotentElem s := hs₀.idempotent.map j
    have h : IsIdempotentElem (s - e) := he.idempotent.sub hs ((mul_comm e s).trans hse) hse
    have htzero : LinearMap.trace K V (R (s - e)) = 0 := by
      rw [map_sub, map_sub, hts, hte, sub_self]
    have hz := (h.map R).eq_zero_of_trace_eq_zero htzero
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hRcs : R (c s) = 1 - R e := by
    have h := congrArg R hcs
    rw [map_add, map_one, hRs, add_comm] at h
    exact eq_sub_of_add_eq h
  have hcomm (a : A) (z : K ⊗[ℚ] F) : Commute (ρ a) (R z) := by
    induction z using TensorProduct.inductionOn with
    | tmul k d =>
      rw [hRtmul]
      have h : Commute (algebraMap F A d) a := _root_.Algebra.commutes d a
      exact (h.symm.map ρ).smul_right k
    | add z w hz hw => rw [map_add]; exact hz.add_right hw
  have hbal (b : forms ρ (I := K)) (x y : V) (z : K ⊗[ℚ] F) :
      b.1 (R z x) y = b.1 x (R (c z) y) := by
    induction z using TensorProduct.inductionOn with
    | tmul k a =>
      change b.1 (R (k ⊗ₜ[ℚ] a) x) y = b.1 x (R (k ⊗ₜ[ℚ] conjQ F a) y)
      rw [hRtmul, hRtmul, ← hstar]
      simp only [LinearMap.smul_apply, map_smul, b.2.2 (algebraMap F A a) x y]
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  have hp := he.idempotent.map R
  have hq := hce.idempotent.map R
  refine finrank_cotangent_of_pair ρ hn hA (R e) (R (c e)) (hcomm · e) (hcomm · (c e))
    hp hq ?_ ?_ ?_ ?_ ?_ (fun b x y => hbal b x y e) ?_
  · rw [← map_mul, he.2 (c e), hece, zero_smul, map_zero]
  · exact Nat.cast_injective (hp.isProj_range.trace.symm.trans hte)
  · exact Nat.cast_injective (hq.isProj_range.trace.symm.trans (htce.trans (Nat.cast_mul _ _).symm))
  · rintro a _ ⟨x, rfl⟩
    change (ρ (algebraMap F A a) * R e) x = _
    rw [← hR_one_tmul, ← map_mul, he.2, map_smul, LinearMap.smul_apply,
      tensorEval_tmul, one_mul]
  · rintro a _ ⟨x, rfl⟩
    change (ρ (star (algebraMap F A a)) * R (c e)) x = _
    rw [hstar, ← hR_one_tmul, ← map_mul, hce.2, map_smul, LinearMap.smul_apply,
      AlgHom.comp_apply, show c (1 ⊗ₜ[ℚ] conjQ F a) = 1 ⊗ₜ[ℚ] conjQ F (conjQ F a) from rfl,
      conjQ_conjQ, tensorEval_tmul, one_mul]
  · intro b x y
    simpa only [hRs, hRcs] using hbal b x y s

end CM

end Langlands.Shimura.HarrisTaylor
