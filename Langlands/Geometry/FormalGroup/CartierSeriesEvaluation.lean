import Langlands.Geometry.FormalGroup.CartierCovectorDual
import Langlands.Geometry.FormalGroup.CartierDiagonalLift
import Langlands.Geometry.FormalGroup.CartierDiagonalOperators

/-! # Series evaluation of a functional on a Dieudonné module -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierDual
open WittCovector CartierSeries CartierSeries.Diagonal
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

/-- The diagonal read from the two shifted arguments. -/
def summand (u : D) (x : M) (i j : ℕ) : CW :=
  lift i j (((dualV p k F)^[i] u) (V^[j] x))

include h in
theorem ray_eq_summand (u : D) (x : M) {m : ℕ} (hm : Cut (entry p k F V u x) m) (i j : ℕ) :
    ray p (entry p k F V u x) m i j = summand F V u x i j := by
  apply Full.ext
  intro l
  rw [ray_coeff p hm, summand, lift_coeff]
  split
  · rename_i hl
    rw [← entry_diagonal p k F V h, Nat.add_sub_of_le hl]
  · rfl

/-- Symmetric partial sums, including the central diagonal once. -/
def partialEval (u : D) (x : M) (n : ℕ) : CW :=
  (∑ i ∈ Finset.range n, summand F V u x i 0) +
  (∑ j ∈ Finset.range n, summand F V u x 0 (j+1))

include h in
theorem converges_partialEval (u : D) (x : M) {z : CW}
    (hz : Expands p (entry p k F V u x) z) : Converges (partialEval F V u x) z := by
  obtain ⟨m, y, w, hm, hy, hw, rfl⟩ := hz
  have he := hy.add hw
  simp only [horizontal, vertical, ray_eq_summand F V h u x hm] at he
  exact he

private theorem iter_add {A : Type v} [AddCommGroup A] (f : A → A)
    (hf : ∀ a b, f (a+b) = f a + f b) (n : ℕ) (a b : A) :
    f^[n] (a+b) = f^[n] a + f^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, hf]

theorem iter_smul (j : ℕ) (a : W) (x : M) :
    V^[j] (a • x) = inverseFrobeniusIter p k j a • V^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_smulₛₗ, Function.iterate_succ_apply']
    rfl

private theorem summand_add_left (u v : D) (x : M) (i j : ℕ) (hij : i = 0 ∨ j = 0) :
    summand F V (u+v) x i j = summand F V u x i j + summand F V v x i j := by
  unfold summand
  rw [iter_add _ (map_add (dualV p k F)), LinearMap.add_apply, lift_add i j hij]

private theorem summand_add_right (u : D) (x y : M) (i j : ℕ) (hij : i = 0 ∨ j = 0) :
    summand F V u (x+y) i j = summand F V u x i j + summand F V u y i j := by
  unfold summand
  rw [iter_add _ (map_add V), map_add, lift_add i j hij]

private theorem summand_smul (u : D) (a : W) (x : M) (i j : ℕ) (hij : i = 0 ∨ j = 0) :
    summand F V u (a • x) i j = a • summand F V u x i j := by
  unfold summand
  rw [iter_smul, map_smul, lift_smul i j hij]

variable (hw : WittSumsStatement p k) (ht : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0)

include h h' hw ht in
theorem exists_seriesEval (u : D) (x : M) : ∃ z, Expands p (entry p k F V u x) z := by
  obtain ⟨m, hm⟩ := ht x
  exact expands_exists p hw (m := m) (entry_vanish p k F V h h' u x m hm)

/-- Series evaluation at the functional `u`, as a linear map on the original module. -/
def seriesEval (u : D) : M →ₗ[W] CW where
  toFun x := (exists_seriesEval F V h h' hw ht u x).choose
  map_add' x y := by
    have hc (z : M) := converges_partialEval F V h u z
      (exists_seriesEval F V h h' hw ht u z).choose_spec
    apply (hc (x+y)).unique_of_shift ((hc x).add (hc y)) 0 0
    intro n
    simp only [partialEval, summand_add_right F V u x y _ 0 (Or.inr rfl),
      summand_add_right F V u x y 0 _ (Or.inl rfl), Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    have hc (z : M) := converges_partialEval F V h u z
      (exists_seriesEval F V h h' hw ht u z).choose_spec
    apply (hc (a • x)).unique_of_shift ((hc x).smul a) 0 0
    intro n
    simp only [partialEval, summand_smul F V u a x _ 0 (Or.inr rfl),
      summand_smul F V u a x 0 _ (Or.inl rfl), smul_add, Finset.smul_sum]

local notation "g" => seriesEval F V h h' hw ht

theorem seriesEval_expands (u : D) (x : M) : Expands p (entry p k F V u x) (g u x) :=
  (exists_seriesEval F V h h' hw ht u x).choose_spec

theorem seriesEval_converges (u : D) (x : M) : Converges (partialEval F V u x) (g u x) :=
  converges_partialEval F V h u x (seriesEval_expands F V h h' hw ht u x)

theorem seriesEval_add (u v : D) : g (u+v) = g u + g v := by
  apply LinearMap.ext
  intro x
  have hc (w : D) := seriesEval_converges F V h h' hw ht w x
  apply (hc (u+v)).unique_of_shift ((hc u).add (hc v)) 0 0
  intro n
  simp only [partialEval, summand_add_left F V u v x _ 0 (Or.inr rfl),
    summand_add_left F V u v x 0 _ (Or.inl rfl), Finset.sum_add_distrib]
  abel

theorem seriesEval_F (u : D) (x : M) :
    g u (F x) = Full.frobenius (k := k) (g u x) :=
  ((seriesEval_expands F V h h' hw ht u x).frobenius
    (seriesEval_expands F V h h' hw ht u (F x)) (entry_F p k F V h h' u x)).symm

theorem seriesEval_V (u : D) (x : M) :
    g u (V x) = Full.verschiebung (k := k) (g u x) :=
  ((seriesEval_expands F V h h' hw ht u x).verschiebung
    (seriesEval_expands F V h h' hw ht u (V x)) (entry_V p k F V u x)).symm

theorem seriesEval_dualV (u : D) (x : M) :
    g (dualV p k F u) x = Full.map (dilate p k) (g u x) :=
  ((seriesEval_expands F V h h' hw ht u x).dilate
    (seriesEval_expands F V h h' hw ht (dualV p k F u) x) (entry_dualV p k F V u x)).symm

variable {N : Type v} [AddCommGroup N] [Module (WittVector p k) N]
  (G : N →ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom] N)
  (U : N →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom] N)
  (e : ∀ y, G (U y) = p • y) (e' : ∀ y, U (G y) = p • y)
  (et : ∀ y : N, ∃ n : ℕ, p ^ n • y = 0)

theorem seriesEval_comp (f : N →ₗ[W] M) (hf : ∀ y, f (G y) = F (f y))
    (hv : ∀ y, f (U y) = V (f y)) (u : D) (y : N) :
    seriesEval G U e e' hw et (u.comp f) y = g u (f y) := by
  have hi (i : ℕ) (z : N) : ((dualV p k G)^[i] (u.comp f)) z =
      ((dualV p k F)^[i] u) (f z) := by
    induction i generalizing z with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply', dualV_apply, ih, hf]
  have he : entry p k G U (u.comp f) y = entry p k F V u (f y) := by
    funext i j
    have hv' : Function.Semiconj f U V := hv
    rw [entry, entry, hi, hv'.iterate_right j y]
  have hz := seriesEval_expands G U e e' hw et (u.comp f) y
  rw [he] at hz
  exact hz.unique p (seriesEval_expands F V h h' hw ht u (f y))

end Langlands.DieudonneCovectors.CartierDual
