import Langlands.Geometry.FormalGroup.CartierSeriesEvaluation

/-! # Scaling and coefficient Frobenius on the series evaluation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierDual
open WittCovector CartierSeries CartierSeries.Diagonal
open WittVector (teichmuller)
universe u v
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "E" => EventuallyZero p k k
local notation "CW" => Full p (C p k)
variable {M : Type v} [AddCommGroup M] [Module (WittVector p k) M]
local notation "D" => (M →ₗ[W] E)
variable (F : M →ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom] M)
  (V : M →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom] M)
  (h : ∀ x, F (V x) = p • x) (h' : ∀ x, V (F x) = p • x)
variable (hw : WittSumsStatement p k) (ht : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0)
local notation "g" => seriesEval F V h h' hw ht

include h in
theorem summand_coeff (u : D) (x : M) (i j l : ℕ) :
    (summand F V u x i j).coeff l = if j ≤ l then
      term p (i+(l-j)) (entry p k F V u x (i+(l-j)) l) else 0 := by
  rw [summand, lift_coeff, ← entry_diagonal p k F V h]
  split
  · rename_i hl
    rw [Nat.add_sub_of_le hl]
  · rfl

private theorem transport (u v : D) (x y : M) (f : CW →+ CW)
    (w : ℚ → k → k) (w0 : ∀ q, w q 0 = 0)
    (hf : ∀ z l q, CartierSeries.coeff ((f z).coeff l) q = w q (CartierSeries.coeff (z.coeff l) q))
    (he : ∀ i j, entry p k F V v y i j = w (exponent p i) (entry p k F V u x i j)) :
    g v y = f (g u x) := by
  have hs (i j : ℕ) : summand F V v y i j = f (summand F V u x i j) := by
    apply Full.ext
    intro l
    apply CartierSeries.ext
    intro q
    rw [hf, summand_coeff F V h, summand_coeff F V h]
    split
    · rw [coeff_term, coeff_term, he]
      split
      · subst q; rfl
      · exact (w0 _).symm
    · simp [w0]
  have hp (n : ℕ) : partialEval F V v y n = f (partialEval F V u x n) := by
    simp only [partialEval, map_add, map_sum, hs]
  apply Full.ext
  intro l
  apply CartierSeries.ext
  intro q
  obtain ⟨i, hi⟩ := (seriesEval_converges F V h h' hw ht v y).eventually l q
  obtain ⟨j, hj⟩ := (seriesEval_converges F V h h' hw ht u x).eventually l q
  rw [hf, ← hi (i+j) (by omega), hp, hf, hj _ (by omega)]

/-- Coefficientwise Frobenius on the series in each covector position. -/
def coeffFrob (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] :
    Full p (C p k) →+ Full p (C p k) := by
  letI : Algebra (ZMod p) (C p k) := ZMod.algebra _ _
  let f := CartierSeries.map p (_root_.frobenius k p)
  let a := algebraMap (ZMod p) (C p k)
  let b : C p k →ₐ[ZMod p] C p k :=
    { f with commutes' := fun c => DFunLike.congr_fun (RingHom.ext_zmod (f.comp a) a) c }
  exact (Full.map b).toAddMonoidHom

omit [PerfectRing k p] in
theorem coeffFrob_coeff (z : CW) (l : ℕ) (q : ℚ) :
    CartierSeries.coeff ((coeffFrob p k z).coeff l) q = (CartierSeries.coeff (z.coeff l) q)^p :=
  coeff_map p (_root_.frobenius k p) _ _

theorem seriesEval_dualF (u : D) (x : M) (l : ℕ) (q : ℚ) :
    CartierSeries.coeff ((g (dualF p k V u) x).coeff l) q =
      (CartierSeries.coeff ((g u (V x)).coeff l) q)^p := by
  rw [transport F V h h' hw ht u (dualF p k V u) (V x) x (coeffFrob p k)
    (fun _ a => a^p) (fun _ => zero_pow (Fact.out : p.Prime).ne_zero) coeffFrob_coeff
    (fun i j => by rw [entry_dualF p k F V h h', entry_V]), coeffFrob_coeff]

private theorem twist_teich (r : ℕ → k) (hr : ∀ i, r (i+1)^p = r i) (m : ℕ) :
    inverseFrobeniusIter p k m (teichmuller p (r 0)) = teichmuller p (r m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (σ).symm (inverseFrobeniusIter p k m _) = _
    rw [ih, RingEquiv.symm_apply_eq]
    change _ = WittVector.frobenius (teichmuller p (r (m+1)))
    rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]
    exact congrArg (teichmuller p) (hr m).symm

private theorem teich_head (r : ℕ → k) (hr : ∀ i, r (i+1)^p = r i) (z : E) :
    WittCovector.coeff p k k (teichmuller p (r 0) • z) 0 =
      r 0 * WittCovector.coeff p k k z 0 := by
  obtain ⟨m, hm⟩ := coeff_eventuallyZero p k k z
  obtain ⟨w, rfl⟩ := exists_window z hm
  have he (n : ℕ) : r n ^ (p^n) = r 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_mul, hr, ih]
  rw [smul_window, twist_teich r hr, mul_comm, Diagonal.window_coeff, Diagonal.window_coeff,
    ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _), Nat.sub_zero, mul_teich_coeff,
    he, mul_comm]

private theorem entry_scale (u : D) (x : M) (r : ℕ → k) (hr : ∀ i, r (i+1)^p = r i) (i j : ℕ) :
    entry p k F V (teichmuller p (r 0) • u) x i j = r i * entry p k F V u x i j := by
  have ht' : ∀ l, r (i+(l+1)) ^ p = r (i+l) := fun l => hr (i+l)
  unfold entry
  rw [iter_smul, twist_teich r hr, LinearMap.smul_apply]
  exact teich_head (fun l => r (i+l)) ht' _

theorem seriesEval_scale (u : D) (x : M) (r : ℕ → k) (hr : ∀ i, r (i+1)^p = r i) :
    g (teichmuller p (r 0) • u) x = Full.map (scale (Weight.ofRoots p r hr)) (g u x) := by
  let w := Weight.ofRoots p r hr
  refine transport F V h h' hw ht u _ x x (Full.map (scale w)).toAddMonoidHom
    (fun q a => w.val q * a) (fun _ => mul_zero _) (fun z l q => coeff_scale w _ _) ?_
  intro i j
  have he : w.val (exponent p i) = r i ^ (1 : ℕ) :=
    Weight.ofRoots_val r hr (exponent_pos p i).le (by simpa using exponent_spec p i)
  rw [he, pow_one, entry_scale F V u x r hr]

theorem seriesEval_normalized (u : D) (x : M) (j : ℕ) :
    CartierSeries.coeff ((g u x).coeff j) 0 = 0 := by
  have hz : g 0 = 0 := by
    have he := seriesEval_add F V h h' hw ht 0 0
    rw [zero_add] at he
    exact (add_left_cancel ((add_zero _).trans he)).symm
  have he := seriesEval_scale F V h h' hw ht u x (fun _ => 0)
    (fun _ => zero_pow (Fact.out : p.Prime).ne_zero)
  rw [WittVector.teichmuller_zero, zero_smul, hz, LinearMap.zero_apply] at he
  have hc := congrArg (fun z : CW => CartierSeries.coeff (z.coeff j) 0) he
  simp only [Full.coeff_zero, CartierSeries.coeff_zero, Full.map_coeff,
    coeff_scale, Weight.zero, one_mul] at hc
  exact hc.symm

theorem roots_exist (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
    (a : k) : ∃ r : ℕ → k, r 0 = a ∧ ∀ i, r (i+1)^p = r i := by
  refine ⟨fun i => (_root_.frobeniusEquiv k p).symm^[i] a, rfl, fun i => ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact (_root_.frobeniusEquiv k p).apply_symm_apply _

end Langlands.DieudonneCovectors.CartierDual
