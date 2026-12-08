import Langlands.BaseChange.CyclicSteinbergSimpleGenerator
import Langlands.BaseChange.CyclicSteinbergWeylSupport
import Langlands.Group.GL.InversionRoots
import Langlands.Representation.Classification.SegmentFullJacquetCentral

/-!
# Column-invariant vectors and the cyclic row shift

For injective parameters and \(q+1\ne0\), the simple \(q\)-eigenvalue
condition forces constant coefficients across the transposition of two
distinct indices. In the rectangular model, column-invariant
coefficients supported on row-decreasing permutations are fixed by the
permutation of the rows.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicSteinbergColumnInvariants

open CyclicSteinbergSimpleGenerator CyclicSteinbergWeylSupport

section Simple

variable {α k : Type*} [Fintype α] [DecidableEq α] [Field k]

local notation "W" => Equiv.Perm α

private theorem simpleGenerator_mulVec_apply (q : k) (χ : α → k) (i j : α) (x : W → k) (w : W) :
    (simpleGenerator q χ i j).mulVec x w =
      simpleCoefficient q χ i j w * x w +
        simpleCoefficient q χ i j (Equiv.swap i j * w) * x (Equiv.swap i j * w) - x w := by
  simp only [simpleGenerator, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_diagonal, swapMatrix, Matrix.permMatrix_mulVec,
    Function.comp_apply, Pi.add_apply, Pi.sub_apply]
  rfl

/-- For injective parameters, distinct reflected indices and \(q+1\ne0\),
the simple \(q\)-eigenvectors in the specialized Weyl basis are exactly
those with equal coefficients across the reflection. -/
theorem simpleGenerator_mulVec_eq_smul_iff (q : k) {χ : α → k} (hχ : Function.Injective χ)
    {i j : α} (hij : i ≠ j) (hq : q + 1 ≠ 0) (x : W → k) :
    (simpleGenerator q χ i j).mulVec x = q • x ↔
      ∀ w, x (Equiv.swap i j * w) = x w := by
  let d := simpleCoefficient q χ i j
  let s := Equiv.swap i j
  have hd (w : W) : d w + d (s * w) = q + 1 := simpleCoefficient_add_swap q hχ hij w
  constructor
  · intro hx
    have hzero (w : W) : d (s * w) * (x (s * w) - x w) = 0 := by
      have h := congrFun hx w
      rw [simpleGenerator_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
      change d w * x w + d (s * w) * x (s * w) - x w = q * x w at h
      linear_combination h - x w * hd w
    intro w
    by_contra hn
    have hz := hzero (s * w)
    have hs : s * (s * w) = w := Equiv.swap_mul_self_mul _ _ _
    rw [hs] at hz
    have ha := (mul_eq_zero.mp (hzero w)).resolve_right (sub_ne_zero.mpr hn)
    have hb := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (fun he => hn he.symm))
    exact hq (by simpa only [ha, hb, add_zero] using (hd w).symm)
  · intro hx
    funext w
    rw [simpleGenerator_mulVec_apply, Pi.smul_apply, smul_eq_mul, hx w]
    change d w * x w + d (s * w) * x w - x w = q * x w
    linear_combination x w * hd w

end Simple

/-- Invariance under all adjacent transpositions within an ordered interval
partition gives invariance under the permutations preserving its fibers. -/
theorem left_invariant_of_adjacent {n : ℕ} {k : Type*} {block : Fin n → ℕ} (hblock : Monotone block)
    (x : Equiv.Perm (Fin n) → k)
    (hadj : ∀ i j : Fin n, j.val = i.val + 1 → block i = block j →
      ∀ w, x (Equiv.swap i j * w) = x w)
    (l : Equiv.Perm (Fin n)) (hl : ∀ i, block (l i) = block i) (w : Equiv.Perm (Fin n)) :
    x (l * w) = x w := by
  cases n with
  | zero =>
    have he : l = 1 := Subsingleton.elim _ _
    rw [he, one_mul]
  | succ m =>
    induction l using (measure (Langlands.GeneralLinear.permutationInversionCount (m + 1))).wf.induction
      generalizing w with
    | h l ih =>
      by_cases hl₁ : l = 1
      · rw [hl₁, one_mul]
      obtain ⟨k, hk, hdes⟩ := Langlands.SegmentFullJacquet.exists_descent_of_ne_one hl₁
      let i : Fin (m + 1) := ⟨k, by omega⟩
      let j : Fin (m + 1) := ⟨k + 1, hk⟩
      let s := Equiv.swap i j
      let v := l * s
      have hij : j.val = i.val + 1 := rfl
      have hlt : i < j := by omega
      have hlj : l j < l i := hdes
      have hijblock : block i = block j := le_antisymm (hblock hlt.le) (by
        simpa only [hl] using hblock hlj.le)
      have hsv (a : Fin (m + 1)) : block (s a) = block a := by
        dsimp only [s]
        rw [Equiv.swap_apply_def]
        split_ifs with hi hj
        · rw [hi, hijblock]
        · rw [hj, hijblock]
        · rfl
      have hv (a : Fin (m + 1)) : block (v a) = block a := (hl (s a)).trans (hsv a)
      have hlen : Langlands.GeneralLinear.permutationInversionCount (m + 1) v + 1 =
          Langlands.GeneralLinear.permutationInversionCount (m + 1) l :=
        Langlands.GeneralLinear.permutationInversionCount_mul_simpleReflection hij.symm hlj
      have hsmall : Langlands.GeneralLinear.permutationInversionCount (m + 1) v <
          Langlands.GeneralLinear.permutationInversionCount (m + 1) l := by omega
      calc
        x (l * w) = x (v * (s * w)) := by simp [v, s, ← mul_assoc, mul_assoc l]
        _ = x (s * w) := ih v hsmall hv (s * w)
        _ = x w := hadj i j hij hijblock w

section Rectangular

variable {r m : ℕ}

local notation "W" => Equiv.Perm (Fin (r * m))
local notation "L" => columnWeylSubgroup r m
local notation "u" => interleaveRows r m
local notation "v" => reverseRows r m

private theorem reverseRows_sq : v * v = (1 : W) := by
  apply Equiv.ext
  intro i
  obtain ⟨⟨h, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [Equiv.Perm.mul_apply, reverseRows_apply, Fin.rev_rev, Equiv.Perm.one_apply]

private theorem swap_mem_column_of_eq {i j : Fin (r * m)}
    (hcol : ((columnEquiv r m).symm i).1 = ((columnEquiv r m).symm j).1) :
    Equiv.swap i j ∈ L := by
  intro t
  rw [Equiv.swap_apply_def]
  split_ifs with hi hj
  · simpa only [hi] using hcol.symm
  · simpa only [hj] using hcol
  · rfl

private theorem column_of_ne_zero (x : W → ℂ)
    (hsupp : ∀ w, x w ≠ 0 → ∀ h : Fin r, StrictAnti fun k : Fin m => w (finProdFinEquiv (h, k)))
    (hleft : ∀ l ∈ L, ∀ w, x (l * w) = x w) {w : W} (hw : x w ≠ 0) :
    ∃ l ∈ L, w = l * u := by
  let p := w * v
  have hdec := hsupp w hw
  have hincr (h : Fin r) : StrictMono fun k : Fin m => p (finProdFinEquiv (h, k)) := by
    intro a b hab
    simpa only [p, Equiv.Perm.mul_apply, reverseRows_apply] using hdec h (Fin.rev_lt_rev.mpr hab)
  have hinj (h : Fin r) : Function.Injective (imageColumn p h) := by
    have hne {a b : Fin m} (hab : a < b) : imageColumn p h a ≠ imageColumn p h b := by
      intro he
      let A := p (finProdFinEquiv (h, a))
      let B := p (finProdFinEquiv (h, b))
      let t := Equiv.swap A B
      have ht : t ∈ L := swap_mem_column_of_eq he
      have htw : x (t * w) ≠ 0 := by rw [hleft t ht]; exact hw
      have hbad := hsupp (t * w) htw h (Fin.rev_lt_rev.mpr hab)
      have ha : A = w (finProdFinEquiv (h, a.rev)) := by
        simp only [A, p, Equiv.Perm.mul_apply, reverseRows_apply]
      have hb : B = w (finProdFinEquiv (h, b.rev)) := by
        simp only [B, p, Equiv.Perm.mul_apply, reverseRows_apply]
      simp only [Equiv.Perm.mul_apply, ← ha, ← hb, t, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at hbad
      exact (hincr h hab).not_gt hbad
    intro a b hab
    by_contra hne'
    obtain hlt | hlt := lt_or_gt_of_ne hne'
    · exact hne hlt hab
    · exact hne hlt hab.symm
  obtain ⟨l, hl, h⟩ := (rowIncreasing_no_repeatedColumn_iff p).mp ⟨hincr, hinj⟩
  refine ⟨l, hl, ?_⟩
  simpa only [p, mul_assoc, reverseRows_sq, mul_one] using h

/-- On the column-invariant decreasing support, right permutation of the
rows fixes all coefficients, including the cyclic row shift. -/
theorem right_rowPermutation_invariant (x : W → ℂ)
    (hsupp : ∀ w, x w ≠ 0 → ∀ h : Fin r, StrictAnti fun k : Fin m => w (finProdFinEquiv (h, k)))
    (hleft : ∀ l ∈ L, ∀ w, x (l * w) = x w) (a : Equiv.Perm (Fin r)) (w : W) :
    x (w * permuteRows m a) = x w := by
  let s := permuteRows m a
  let c := u * s * u⁻¹
  have hc : c ∈ L := interleaveRows_conj_permuteRows_mem a
  have hcs : c * u = u * s := by simp [c, mul_assoc]
  by_cases hw : ∃ l ∈ L, w = l * u
  · obtain ⟨l, hl, rfl⟩ := hw
    change x ((l * u) * s) = x (l * u)
    rw [mul_assoc, ← hcs, hleft l hl, hleft c hc, hleft l hl]
  · have hws : ¬ ∃ l ∈ L, w * s = l * u := by
      rintro ⟨l, hl, he⟩
      apply hw
      refine ⟨l * c⁻¹, (columnWeylSubgroup r m).mul_mem hl ((columnWeylSubgroup r m).inv_mem hc), ?_⟩
      have hc' : c⁻¹ * u = u * s⁻¹ := by
        dsimp only [c]
        group
      calc
        w = (w * s) * s⁻¹ := by simp [mul_assoc]
        _ = (l * c⁻¹) * u := by rw [he, mul_assoc, mul_assoc l, hc']
    have hzero : x w = 0 := by
      by_contra hn
      exact hw (column_of_ne_zero x hsupp hleft hn)
    have hzero' : x (w * s) = 0 := by
      by_contra hn
      exact hws (column_of_ne_zero x hsupp hleft hn)
    exact hzero'.trans hzero.symm

end Rectangular

end Langlands.BaseChange.CyclicSteinbergColumnInvariants

namespace Langlands.BaseChange

open CyclicSteinbergWeylSupport

/-- Column invariance and decreasing row support force invariance under
right permutation of the rows in the rectangular Weyl model. -/
def CyclicSteinbergColumnInvariantsStatement : Prop :=
  ∀ (r m : ℕ) (x : Equiv.Perm (Fin (r * m)) → ℂ),
    (∀ w, x w ≠ 0 → ∀ h : Fin r, StrictAnti fun k : Fin m => w (finProdFinEquiv (h, k))) →
    (∀ l ∈ columnWeylSubgroup r m, ∀ w, x (l * w) = x w) →
    ∀ a : Equiv.Perm (Fin r), ∀ w, x (w * permuteRows m a) = x w

theorem cyclicSteinbergColumnInvariants : CyclicSteinbergColumnInvariantsStatement := by
  intro r m x hsupp hleft a w
  exact CyclicSteinbergColumnInvariants.right_rowPermutation_invariant x hsupp hleft a w

end Langlands.BaseChange
