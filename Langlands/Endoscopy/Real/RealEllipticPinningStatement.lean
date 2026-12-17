import Langlands.Endoscopy.Real.RealEllipticDescentStatement

/-! # Rank one pinning on the signed vector axes -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin EllipticKostant EllipticWord EllipticFiltration
  EllipticPosition EllipticSplitting

/-- Reciprocal entries in the two triangular charts at a simple wall. -/
def RealEllipticPinningStatement : Prop :=
  ∀ (m : ℕ) (a : Upper m), EllipticWord.height m (coroot a) = 1 →
    ∀ A Q : Mat m, Raises grade A → Monomial (switch a) Q → Lower (A * Q * A) →
      (A * Q * A) (row a) (col a) * A (col a) (row a) = 1

namespace EllipticPinning

variable {m n : ℕ} [NeZero m]

/-- A one-parameter subgroup evaluated at two, with its unique weight four. -/
def probe (i : Index m) : Point (X m) :=
  evaluate (pairing (EllipticAxes.vector i)) (Units.mk0 2 two_ne_zero)

theorem distinguish (i j : Index m) : torus (project (probe i)) j = 4 ↔ j = i := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change (↑((Units.mk0 (2:ℂ) two_ne_zero) ^ (twice i).val j) : ℂ) = 4 ↔ _
      by_cases h : j = i <;> norm_num [twice_apply, h]
    | inr j =>
      change (↑(((Units.mk0 (2:ℂ) two_ne_zero) ^ (twice i).val j)⁻¹) : ℂ) = 4 ↔ _
      by_cases h : j = i <;> norm_num [twice_apply, h]
  | inr i =>
    cases j with
    | inl j =>
      change (↑((Units.mk0 (2:ℂ) two_ne_zero) ^ (-twice i).val j) : ℂ) = 4 ↔ _
      by_cases h : j = i <;> norm_num [twice_apply, h]
    | inr j =>
      change (↑(((Units.mk0 (2:ℂ) two_ne_zero) ^ (-twice i).val j)⁻¹) : ℂ) = 4 ↔ _
      by_cases h : j = i <;> norm_num [twice_apply, h]

variable {G L : Type*} [Group G] {ρ : G →* Mat m} {ι : Point (X m) →* G}
  {φ : Wall m → SL →* G}

theorem normalizes_probe (d : OnTorus ι φ) (a : Wall m) (z : ℂˣ) (i : Index m) :
    φ a (EllipticKostant.reflection z) * ι (probe i) =
      ι (probe (switch a.val i)) * φ a (EllipticKostant.reflection z) := by
  rw [EllipticKostant.reflection, map_mul, d.diagonal_eq, mul_assoc]
  unfold probe
  rw [d.conjugate, EllipticAxes.vector_reflect, ← mul_assoc, ← map_mul ι, mul_comm (evaluate (exponent a.val) z),
    map_mul, mul_assoc]

theorem monomial (t : VectorTorus ρ ι) (d : OnTorus ι φ) (a : Wall m) (z : ℂˣ) :
    Monomial (switch a.val) (ρ (φ a (EllipticKostant.reflection z))⁻¹) := by
  let g := φ a (EllipticKostant.reflection z)
  let π := switch a.val
  have off (i j : Index m) (h : i ≠ j) : ρ g⁻¹ (π i) j = 0 := by
    have he : g⁻¹ * ι (probe i) = ι (probe (π i)) * g⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, show g * ι (probe (π i)) = _ from
        normalizes_probe d a z (π i)]
      simp [g, π, EllipticAxes.switch_switch]
    have hl := congrArg (fun x => ρ x (π i) j) he
    simp only [map_mul, t.weights, Matrix.mul_diagonal, Matrix.diagonal_mul,
      (distinguish (π i) (π i)).mpr rfl] at hl
    rw [mul_comm (4 : ℂ)] at hl
    exact (mul_eq_mul_left_iff.mp hl).resolve_left (mt (distinguish i j).mp h.symm)
  have nonzero (i : Index m) : ρ g⁻¹ (π i) i ≠ 0 := by
    intro h
    have hz (j : Index m) : ρ g⁻¹ (π i) j = 0 := by
      by_cases hj : i = j
      · exact hj ▸ h
      exact off i j hj
    have he : (ρ g⁻¹ * ρ g) (π i) (π i) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]; simp
    simp [Matrix.mul_apply, hz] at he
  refine ⟨fun i => Units.mk0 _ (nonzero i), fun i j => ?_⟩
  split
  · subst j; rfl
  · exact off i j ‹_›

open Matrix.SpecialLinearGroup

theorem scale (z : ℂˣ) : diagonal z * upper 1 = upper (z.val ^ 2) * diagonal z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonal, upper, diag2_coe, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
      sq]

theorem opposite (z : ℂˣ) : lower (z⁻¹).val =
    upper z.val * (EllipticKostant.reflection z)⁻¹ * upper z.val := by
  have he : (EllipticKostant.reflection z)⁻¹ = EllipticKostant.reflection (-z) := by
    apply inv_eq_iff_mul_eq_one.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [EllipticKostant.reflection, diagonal, lift, upper, lower, diag2_coe, transvection_coe,
        Matrix.mul_apply, Fin.sum_univ_two]
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [EllipticKostant.reflection, diagonal, lift, upper, lower, diag2_coe, transvection_coe,
      Matrix.mul_apply, Fin.sum_univ_two]

omit [NeZero m] in
theorem diagonal_pair (a : Upper m) (z : ℂˣ) :
    torus (project (evaluate (exponent a) z)) (col a) = z.val ∧
    torus (project (evaluate (exponent a) z)) (row a) = (z⁻¹).val := by
  rcases a with ⟨p,b⟩
  cases b <;> simp [project, torus, evaluate, col, row, exponent, coroot, axis,
    distinct p, (distinct p).symm]

omit [NeZero m] in
theorem upper_entry (t : VectorTorus ρ ι) (d : OnTorus ι φ) (a : Wall m)
    (h : ρ (φ a (upper 1)) (col a.val) (row a.val) = 1) (z : ℂˣ) :
    ρ (φ a (upper z.val)) (col a.val) (row a.val) = z.val := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z.val zero_lt_two
  have hn : x ≠ 0 := fun he => z.ne_zero (hx.symm.trans (by simp [he]))
  let y := Units.mk0 x hn
  have hxy : y.val ^ 2 = z.val := hx
  have he := congrArg (fun u => ρ (φ a u) (col a.val) (row a.val)) (scale y)
  simp only [map_mul, d.diagonal_eq, t.weights, Matrix.diagonal_mul, Matrix.mul_diagonal,
    (diagonal_pair a.val y).1, (diagonal_pair a.val y).2, hxy, h, mul_one] at he
  rw [← hxy, sq] at he ⊢
  exact (mul_inv_eq_iff_eq_mul₀ y.ne_zero).mp he.symm

/-- Matrix hypotheses on the simple homomorphisms at the pinned positive roots. -/
structure Pinning (ρ : G →* Mat m) (ι : Point (X m) →* G) (φ : Wall m → SL →* G)
    (U V : Subgroup G) : Prop extends OnTorus ι φ where
  pos (a : Wall m) (x : ℂ) : φ a (upper x) ∈ U
  neg (a : Wall m) (x : ℂ) : φ a (lower x) ∈ V
  pinned (a : Wall m) : ρ (φ a (upper 1)) (col a.val) (row a.val) = 1

variable [MulAction G L] {U V : Subgroup G} {matrix : L → Mat m}

theorem lower_entry (hw : RealEllipticWordStatement) (hp : RealEllipticPinningStatement)
    (r : Realization ρ U V matrix) (t : VectorTorus ρ ι) (p : Pinning ρ ι φ U V)
    (a : Wall m) (x : ℂ) : entry ρ a.val (φ a (lower x)) = x := by
  by_cases h : x = 0
  · subst x
    have h0 : lower 0 = 1 := by
      ext i j
      simp [lower]
    simp [entry, h0, off_diagonal]
  let z := (Units.mk0 x h)⁻¹
  have hx : (z⁻¹).val = x := by simp [z]
  have hv : ρ (φ a (lower x)) = ρ (φ a (upper z.val)) *
      ρ (φ a (EllipticKostant.reflection z))⁻¹ * ρ (φ a (upper z.val)) := by
    have hl := opposite z
    rw [hx] at hl
    rw [hl, map_mul (φ a), map_mul (φ a), map_inv (φ a), map_mul, map_mul]
  have hneg := r.negative _ (p.neg a x)
  rw [hv] at hneg
  have hprod := hp m a.val (((hw m).2.1 a.val).mp a.property) _ _
    (r.positive _ (p.pos a z.val)) (monomial t p.toOnTorus a z) hneg
  rw [← hv, upper_entry t p.toOnTorus a (p.pinned a)] at hprod
  unfold entry
  exact (eq_inv_of_mul_eq_one_left hprod).trans (by simp [z])

/-- Transport the initial Lie element backwards along the representatives. -/
def path (φ : Wall m → SL →* G) (Y : L) (b : Word m n) (j : Fin (n+1)) : L :=
  (representative (φ ∘ b) j)⁻¹ • Y

omit [NeZero m] in
@[simp] theorem path_zero (φ : Wall m → SL →* G) (Y : L) (b : Word m n) :
    path φ Y b 0 = Y := by simp [path, representative]

omit [NeZero m] in
theorem path_succ (φ : Wall m → SL →* G) (Y : L) (b : Word m n) (i : Fin n) :
    path φ Y b i.succ = (φ (b i) lift)⁻¹ • path φ Y b i.castSucc := by
  simp only [path, representative, Fin.partialProd_succ, mul_inv_rev, mul_smul, Function.comp_apply]

variable {k : Fin m → ℝ} {Y Z : L}

theorem path_matrix (r : Realization ρ U V matrix) (t : VectorTorus ρ ι)
    (p : Pinning ρ ι φ U V) (hy : matrix Y = Matrix.diagonal (EllipticAxes.frequency k))
    (b : Word m n) (j : Fin (n+1)) :
    matrix (path φ Y b j) = Matrix.diagonal (EllipticAxes.ev k b j) := by
  induction j using Fin.induction with
  | zero => simp [hy, EllipticAxes.ev]
  | succ i ih =>
    have h : EllipticKostant.reflection 1 = lift := by
      have h1 : diagonal 1 = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [diagonal, diag2_coe]
      rw [EllipticKostant.reflection, h1, one_mul]
    have hq := monomial t p.toOnTorus (b i) 1
    rw [h] at hq
    rw [path_succ, r.equivariant, ih, inv_inv]
    exact EllipticAxes.conjugate k b i ρ _ hq

/-- Recover the full filtration model along a word from a single toral element. -/
def model (hw : RealEllipticWordStatement) (hp : RealEllipticPinningStatement)
    (r : Realization ρ U V matrix) (t : VectorTorus ρ ι) (p : Pinning ρ ι φ U V)
    (ha : StrictAnti k) (hk : ∀ i, 0 < k i) (c : Upper m → ℂˣ)
    (hy : matrix Y = Matrix.diagonal (EllipticAxes.frequency k))
    (hz : AtLeast grade (-1) (matrix Z))
    (hc : ∀ a : Upper m, EllipticWord.height m (coroot a) = 1 →
      matrix Z (row a) (col a) = ((c a)⁻¹).val)
    (b : Word m n) (e : Fin n ≃ Upper m)
    (he : ∀ i, act b i.castSucc (coroot (b i).val) = coroot (e i)) :
    Model ρ U V (φ ∘ b) (path φ Y b) Z (data ha hk ∘ e) (fun i => c (b i).val) b where
  matrix := matrix
  equivariant := r.equivariant
  positive := r.positive
  negative := r.negative
  preserves v _ := t.isometry v
  detects := r.detects
  pos i := p.pos (b i)
  neg i := p.neg (b i)
  transvection i := lower_entry hw hp r t p (b i)
  monomial i := monomial t p.toOnTorus (b i)
  toral i := ⟨_, path_matrix r t p hy b i.castSucc, EllipticAxes.ev_difference ha hk b e he i⟩
  bounded := hz
  pinned i := hc _ (((hw m).2.1 _).mp (b i).property)
  fixes i := (EllipticAxes.torus_action k b i ρ (φ (b i)) (monomial t p.toOnTorus (b i))
    matrix r.faithful r.equivariant _ (path_matrix r t p hy b)).1
  reflects i := by rw [path_succ, Function.comp_apply, smul_inv_smul]

end EllipticPinning

end Langlands.Endoscopy.Real
