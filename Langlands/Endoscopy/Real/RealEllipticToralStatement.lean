import Langlands.Endoscopy.Real.RealEllipticAxesStatement
import Langlands.Endoscopy.Real.RealEllipticPositionStatement

/-! # Regular toral Lie elements in the vector representation -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin EllipticWord EllipticFiltration EllipticKostant
  EllipticPosition EllipticAxes EllipticSplitting

/-- The common grade-zero plane creates no extra special orthogonal centralizer. -/
def RealEllipticToralStatement : Prop :=
  ∀ (m : ℕ) (Q : Mat m), EllipticFiltration.Isometry Q → Q.det = 1 →
    (∀ i j, Q i j ≠ 0 → grade i = grade j) → Monomial 1 Q

namespace EllipticToral

variable {m n : ℕ} {k : Fin m → ℝ}

theorem level_eq (ha : StrictAnti k) (hp : ∀ i, 0 < k i) {i j : Half m}
    (he : extend k i = extend k j) : level i = level j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact False.elim ((hp j).ne he)
  | some i =>
    cases j with
    | none => exact False.elim ((hp i).ne' he)
    | some j => rw [ha.injective (show k i = k j from he)]

theorem level_neg (hp : ∀ i, 0 < k i) {i j : Half m}
    (he : extend k i = -extend k j) : level i = -level j := by
  rcases i with _ | i <;> rcases j with _ | j <;> simp only [extend, level] at *
  · simp
  · linarith [hp j]
  · linarith [hp i]
  · linarith [hp i, hp j]

theorem grade_eq_of_frequency (ha : StrictAnti k) (hp : ∀ i, 0 < k i) {i j : Index m}
    (he : frequency k i = frequency k j) : grade i = grade j := by
  have hh := congrArg Complex.im he
  cases i <;> cases j <;> simp [frequency] at hh
  · exact level_eq ha hp hh
  · exact level_neg hp (neg_eq_iff_eq_neg.mp hh)
  · exact (level_neg hp (neg_eq_iff_eq_neg.mp hh.symm)).symm
  · exact congrArg Neg.neg (level_eq ha hp hh)

theorem centralizer (hc : RealEllipticToralStatement) {Q : Mat m} {e : Index m → ℂ}
    (hi : EllipticFiltration.Isometry Q) (hd : Q.det = 1)
    (h : Q * Matrix.diagonal e = Matrix.diagonal e * Q)
    (he : ∀ i j, e i = e j → grade i = grade j) : Monomial 1 Q := by
  apply hc m Q hi hd
  intro i j hij
  have ht := congrArg (fun A : Mat m => A i j) h
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at ht
  exact he i j (mul_right_cancel₀ hij (ht.symm.trans (mul_comm _ _)))

variable {G L : Type*} [Group G] [MulAction G L] {ρ : G →* Mat m}
  {ι : Point (X m) →* G} {U V : Subgroup G} {matrix : L → Mat m}

/-- The subgroup defined by weak triangularity for a matrix and its inverse. -/
def triangularGroup (ρ : G →* Mat m) (d : Index m → ℤ) : Subgroup G where
  carrier := {g | AtLeast d 0 (ρ g) ∧ AtLeast d 0 (ρ g⁻¹)}
  one_mem' := by
    have h : AtLeast d 0 (1 : Mat m) := fun i j hij => Matrix.one_apply_ne (by rintro rfl; omega)
    simp [h]
  mul_mem' := by
    rintro g f ⟨hg,hg'⟩ ⟨hf,hf'⟩
    rw [Set.mem_ofPred_eq, mul_inv_rev, map_mul, map_mul]
    exact ⟨hg.mul hf,hf'.mul hg'⟩
  inv_mem' := by rintro g ⟨hg,hg'⟩; exact ⟨hg',by rwa [inv_inv]⟩

theorem torus_le (t : VectorTorus ρ ι) (d : Index m → ℤ) : ι.range ≤ triangularGroup ρ d := by
  rintro g ⟨x,rfl⟩
  have h (y) : AtLeast d 0 (ρ (ι y)) := by
    rw [t.weights]
    exact fun i j hij => Matrix.diagonal_apply_ne _ (by rintro rfl; omega)
  exact ⟨h x,by rw [← map_inv]; exact h _⟩

theorem disjoint_of_raises {d : Index m → ℤ} {W B : Subgroup G}
    (h : ∀ w ∈ W, Raises d (ρ w)) (hker : ∀ w ∈ W, ρ w = 1 → w = 1)
    (hl : B ≤ triangularGroup ρ (-d)) : W ⊓ B = ⊥ := by
  apply eq_bot_iff.mpr
  rintro w ⟨hw,hb⟩
  apply Subgroup.mem_bot.mpr
  apply hker w hw
  have hu := h w hw
  have hv : AtLeast (-d) 0 (ρ w) := (hl hb).1
  ext i j
  by_cases hij : d i - d j < 1
  · exact sub_eq_zero.mp (hu i j hij)
  have hne : i ≠ j := by rintro rfl; omega
  rw [Matrix.one_apply_ne hne]
  exact hv i j (by simp only [Pi.neg_apply]; omega)

theorem opposite (r : Realization ρ U V matrix) (t : VectorTorus ρ ι)
    (hu : ∀ u ∈ U, ρ u = 1 → u = 1) : U ⊓ (V ⊔ ι.range) = ⊥ := by
  apply disjoint_of_raises r.positive hu
  apply sup_le _ (torus_le t _)
  intro v hv
  exact ⟨(r.negative v hv).weak,(r.negative _ (V.inv_mem hv)).weak⟩

theorem disjoint (r : Realization ρ U V matrix) (t : VectorTorus ρ ι)
    (hv : ∀ v ∈ V, ρ v = 1 → v = 1) : V ⊓ ι.range = ⊥ :=
  disjoint_of_raises r.negative hv (torus_le t _)

/-- For even `m` the quasi-split form interchanges the two axes in the last plane. -/
def realIndex (m : ℕ) : Equiv.Perm (Index m) :=
  if Even m then Equiv.swap (.inl none) (.inr none) else 1

theorem realIndex_frequency (k : Fin m → ℝ) (i : Index m) :
    frequency k (realIndex m i) = frequency k i := by
  unfold realIndex
  split
  · rcases i with (_ | i) | (_ | i) <;> simp [Equiv.swap_apply_def, frequency, extend]
  simp

variable [NeZero m] {S : MulAut G} {τ : L → L} {H : Fin (n+1) → L} {Z : L} {b : Word m n}

theorem regular (r : Realization ρ U V matrix) (t : VectorTorus ρ ι)
    (hs : RealEllipticSpinStatement.{0}) (hc : RealEllipticToralStatement)
    {x : L} {e : Index m → ℂ} (hx : matrix x = Matrix.diagonal e)
    (he : ∀ i j, e i = e j → grade i = grade j) (g : G) (hg : g • x = x) : g ∈ ι.range := by
  have h := r.mul g x
  rw [hg, hx] at h
  exact t.toral hs (centralizer hc (t.isometry g) (t.special g) h he)

theorem real_endpoint (hw : RealEllipticWordStatement) (ho : RealEllipticAxesStatement)
    (r : Realization ρ U V matrix)
    (hr : ∀ x i j, matrix (τ x) i j = star (matrix x (realIndex m i) (realIndex m j)))
    (hH : ∀ j, matrix (H j) = Matrix.diagonal (ev k b j))
    (he : remaining (act b (Fin.last n)) = ∅) : τ (H 0) = H (Fin.last n) := by
  apply r.faithful
  ext i j
  rw [hr, hH, hH]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ev_last ho hw k b he]
    simp [ev, realIndex_frequency]
  rw [Matrix.diagonal_apply_ne _ ((realIndex m).injective.ne hij), Matrix.diagonal_apply_ne _ hij,
    star_zero]

/-- Rationality, regularity and opposite radical intersections for the moving diagonal. -/
theorem rational (r : Realization ρ U V matrix) (t : VectorTorus ρ ι)
    (hs : RealEllipticSpinStatement.{0}) (hc : RealEllipticToralStatement)
    (hw : RealEllipticWordStatement) (ho : RealEllipticAxesStatement)
    (hu : ∀ u ∈ U, ρ u = 1 → u = 1) (hv : ∀ v ∈ V, ρ v = 1 → v = 1)
    (hu' : ∀ u ∈ U, S u ∈ U) (hv' : ∀ v ∈ V, S v ∈ V)
    (heq : ∀ (g : G) (x : L), τ (g • x) = S g • τ x) (hz : τ Z = Z)
    (hr : ∀ x i j, matrix (τ x) i j = star (matrix x (realIndex m i) (realIndex m j)))
    (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (hH : ∀ j, matrix (H j) = Matrix.diagonal (ev k b j))
    (he : remaining (act b (Fin.last n)) = ∅) : Rational ι U V H Z S τ where
  opposite := opposite r t hu
  disjoint := disjoint r t hv
  stableU := hu'
  stableV := hv'
  equivariant := heq
  real := hz
  endpoint := real_endpoint hw ho r hr hH he
  regular := regular r t hs hc (hH 0) (by
    intro i j hij
    exact grade_eq_of_frequency ha hp (by simpa [ev] using hij))
  regular_end := regular r t hs hc (hH (Fin.last n)) (by
    intro i j hij
    rw [ev_last ho hw k b he, ev_last ho hw k b he] at hij
    exact grade_eq_of_frequency ha hp (by simpa [ev] using star_injective hij))

end EllipticToral

end Langlands.Endoscopy.Real
