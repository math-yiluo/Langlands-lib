import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure
import Langlands.Endoscopy.Classical.TitsEvenActionMatrix
import Langlands.Endoscopy.Classical.EvenOrthogonalFlagFactorization

/-! # Conjugation of the root vectors of `SO_{2m+2}` by Tits-pinned Weyl elements -/

noncomputable section

open Matrix

namespace Langlands.Endoscopy.GenericIntertwining

namespace EvenOrthogonalArthurMeasure

open EvenOrthogonal.MatrixModel SelfDualBlocks

universe u v

section Monomial

variable {N : ℕ} {L : Type u} [Field L]

theorem mul_single_mul (A B : Matrix (Fin N) (Fin N) L) (x y : Fin N) :
    A * Matrix.single x y 1 * B = Matrix.of fun i j => A i x * B y j := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.of_apply, ite_and, mul_ite, mul_one,
    mul_zero]
  simp [Finset.sum_ite_eq]

theorem monomial_conj_single (σ : Equiv.Perm (Fin N)) (c : Fin N → Lˣ) (x y : Fin N) :
    (monomial σ c : Matrix (Fin N) (Fin N) L) * Matrix.single x y 1 *
        (((monomial σ c)⁻¹ : GeneralLinear N L) : Matrix (Fin N) (Fin N) L) =
      ((c x : L) * ((c y)⁻¹ : Lˣ)) • Matrix.single (σ x) (σ y) 1 := by
  rw [mul_single_mul]
  ext i j
  simp only [Matrix.of_apply, monomial_apply, monomial_inv_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul]
  by_cases hi : i = σ x <;> by_cases hj : j = σ y <;> simp [hi, hj, eq_comm]

end Monomial

section Skew

variable (m : ℕ) {K : Type u} [Field K]

theorem skew_smul (J : GeneralLinear (SplitBC.size .sp (m + 1)) K) (a : K)
    (A : Matrix (Coord m) (Coord m) K) : skew m J (a • A) = a • skew m J A := by
  unfold skew
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Conjugation by an isometry `W` from the form `J₀` to the form `J` intertwines
`skew J₀` and `skew J`. -/
theorem conj_skew (W J J₀ : GeneralLinear (SplitBC.size .sp (m + 1)) K)
    (hW : (W : Matrix (Coord m) (Coord m) K)ᵀ * J * W = J₀)
    (A : Matrix (Coord m) (Coord m) K) :
    (W : Matrix (Coord m) (Coord m) K) * skew m J₀ A *
        ((W⁻¹ : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K) =
      skew m J ((W : Matrix (Coord m) (Coord m) K) * A *
        ((W⁻¹ : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K)) := by
  set w : Matrix (Coord m) (Coord m) K := W.val
  set wi : Matrix (Coord m) (Coord m) K := (W⁻¹ : GeneralLinear _ K).val
  set j : Matrix (Coord m) (Coord m) K := J.val
  set ji : Matrix (Coord m) (Coord m) K := (J⁻¹ : GeneralLinear _ K).val
  set j0 : Matrix (Coord m) (Coord m) K := J₀.val
  set j0i : Matrix (Coord m) (Coord m) K := (J₀⁻¹ : GeneralLinear _ K).val
  have hwwi : w * wi = 1 := by simp [w, wi]
  have hwiw : wi * w = 1 := by simp [w, wi]
  have hjji : j * ji = 1 := by simp [j, ji]
  have hjij : ji * j = 1 := by simp [j, ji]
  have hj0 : j0 * j0i = 1 := by simp [j0, j0i]
  have hj0' : j0i * j0 = 1 := by simp [j0, j0i]
  -- `J₀⁻¹ = W⁻¹ J⁻¹ W⁻ᵀ`
  have hinv : j0i = wi * ji * wiᵀ := by
    have h1 : (wi * ji * wiᵀ) * j0 = 1 := by
      rw [← hW]
      calc wi * ji * wiᵀ * (wᵀ * j * w) = wi * ji * (wiᵀ * wᵀ) * j * w := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [← Matrix.transpose_mul, hwwi, Matrix.transpose_one, Matrix.mul_one,
              Matrix.mul_assoc wi ji j, hjij, Matrix.mul_one, hwiw]
    calc j0i = (wi * ji * wiᵀ) * j0 * j0i := by rw [h1, Matrix.one_mul]
      _ = wi * ji * wiᵀ := by rw [Matrix.mul_assoc _ j0 j0i, hj0, Matrix.mul_one]
  unfold skew
  change w * (A - j0i * Aᵀ * j0) * wi = w * A * wi - ji * (w * A * wi)ᵀ * j
  rw [Matrix.mul_sub, Matrix.sub_mul, hinv, ← hW]
  congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc w wi, hwwi, Matrix.one_mul, Matrix.mul_one]

/-- The value of `skew J` on a matrix unit for a monomial Gram matrix `J`. -/
theorem skew_monomial_single (p : Equiv.Perm (Coord m)) (γ : Coord m → Kˣ) (u v : Coord m) :
    skew m (monomial p γ) (Matrix.single u v 1) =
      Matrix.single u v 1 - ((((γ (p.symm v))⁻¹ : Kˣ) : K) * γ (p.symm u)) •
        Matrix.single (p.symm v) (p.symm u) 1 := by
  unfold skew
  congr 1
  rw [Matrix.transpose_single, mul_single_mul]
  have e1 : ∀ i, (v = p i) ↔ (i = p.symm v) := fun i => by rw [Equiv.eq_symm_apply, eq_comm]
  have e2 : ∀ j, (u = p j) ↔ (j = p.symm u) := fun j => by rw [Equiv.eq_symm_apply, eq_comm]
  ext i j
  simp only [Matrix.of_apply, monomial_apply, monomial_inv_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul, e1, e2]
  by_cases hi : i = p.symm v <;> by_cases hj : j = p.symm u <;> simp [hi, hj, eq_comm]

/-- If the permutation of a monomial Gram matrix is involutive and its coefficients are
constant on the orbits, `skew` takes proportional values on the matrix units at `(u, v)`
and at the paired position `(p v, p u)`. -/
theorem skew_monomial_partner (p : Equiv.Perm (Coord m)) (γ : Coord m → Kˣ)
    (hp : ∀ x, p (p x) = x) (hγ : ∀ x, γ (p x) = γ x) (u v : Coord m) :
    skew m (monomial p γ) (Matrix.single (p v) (p u) 1) =
      (-((γ v : K) * (((γ u)⁻¹ : Kˣ) : K))) • skew m (monomial p γ) (Matrix.single u v 1) := by
  have hs : ∀ x, p.symm x = p x := fun x => by
    rw [Equiv.symm_apply_eq, hp]
  rw [skew_monomial_single, skew_monomial_single]
  simp only [hs, hp, hγ, Units.val_inv_eq_inv_val]
  have hu : (γ u : K) ≠ 0 := (γ u).ne_zero
  have hv : (γ v : K) ≠ 0 := (γ v).ne_zero
  rw [smul_sub, smul_smul]
  have e : -((γ v : K) * (γ u : K)⁻¹) * ((γ v : K)⁻¹ * γ u) = -1 := by
    field_simp
  rw [e, neg_one_smul, sub_neg_eq_add, mul_comm (γ u : K)⁻¹, neg_smul, neg_add_eq_sub]

end Skew

section Pairing

variable (m : ℕ)

theorem coord_lt (y : Coord m) : y.val < 2 * (m + 1) := y.isLt

theorem mem_roots {q : Coord m × Coord m} :
    q ∈ roots m ↔ q.1 ≠ q.2 ∧ q.1.val + q.2.val + 1 < 2 * (m + 1) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem val_revPerm (y : Coord m) : (Fin.revPerm y).val = 2 * m + 1 - y.val := by
  rw [Fin.revPerm_apply, Fin.val_rev]
  simp only [SplitBC.size]
  omega

/-- The partner `(p v, p u)` of a position `q = (u, v)` for a permutation `p`. -/
def partner (p : Equiv.Perm (Coord m)) (q : Coord m × Coord m) : Coord m × Coord m :=
  (p q.2, p q.1)

/-- The permutation `p` of a monomial Gram matrix matches the positions `roots m`: it is an
involution, the partner of a position of `roots m` is not in `roots m`, and a position or its
partner lies in `roots m` exactly when its coordinates are distinct, not paired by `p`, and not
both fixed by `p`. -/
structure IsRootPairing (p : Equiv.Perm (Coord m)) : Prop where
  invol : ∀ x, p (p x) = x
  not_mem : ∀ q ∈ roots m, partner m p q ∉ roots m
  mem_or_mem : ∀ u v : Coord m, ((u, v) ∈ roots m ∨ partner m p (u, v) ∈ roots m) ↔
    (u ≠ v ∧ v ≠ p u ∧ ¬(p u = u ∧ p v = v))

theorem isRootPairing_rev : IsRootPairing m Fin.revPerm where
  invol x := Fin.rev_rev x
  not_mem q hq := by
    rw [mem_roots] at hq ⊢
    have h1 := coord_lt m q.1
    have h2 := coord_lt m q.2
    have r1 := val_revPerm m q.1
    have r2 := val_revPerm m q.2
    simp only [partner, ne_eq, Fin.ext_iff] at hq ⊢
    omega
  mem_or_mem u v := by
    have h1 := coord_lt m u
    have h2 := coord_lt m v
    have r1 := val_revPerm m u
    have r2 := val_revPerm m v
    simp only [mem_roots, partner, ne_eq, Fin.ext_iff]
    omega

theorem val_pairPerm (y : Coord m) : (pairPerm m y).val =
    if y.val = m ∨ y.val = m + 1 then y.val else 2 * m + 1 - y.val := by
  have hy := y.isLt
  simp only [SplitBC.size] at hy
  rw [pairPerm_apply]
  by_cases h1 : y = mid m
  · subst h1
    rw [rev_mid, Equiv.swap_apply_right]
    simp [val_mid]
  by_cases h2 : y = mid' m
  · subst h2
    rw [rev_mid', Equiv.swap_apply_left]
    simp [val_mid']
  have h1' : y.val ≠ m := fun h => h1 (Fin.ext h)
  have h2' : y.val ≠ m + 1 := fun h => h2 (Fin.ext h)
  rw [Equiv.swap_apply_of_ne_of_ne]
  · have r : (Fin.rev y).val = 2 * (m + 1) - (y.val + 1) := Fin.val_rev y
    have hy' := coord_lt m y
    simp only [h1', h2', or_self, ↓reduceIte]
    omega
  · intro h
    apply h2
    rw [← rev_mid, ← h, Fin.rev_rev]
  · intro h
    apply h1
    rw [← rev_mid', ← h, Fin.rev_rev]

theorem isRootPairing_pair : IsRootPairing m (pairPerm m) where
  invol x := by
    apply Fin.ext
    have hx := x.isLt
    simp only [SplitBC.size] at hx
    rw [val_pairPerm, val_pairPerm]
    split_ifs <;> omega
  not_mem q hq := by
    rw [mem_roots] at hq ⊢
    have h1 := q.1.isLt
    have h2 := q.2.isLt
    simp only [partner, ne_eq, Fin.ext_iff, val_pairPerm, SplitBC.size] at hq h1 h2 ⊢
    split_ifs <;> omega
  mem_or_mem u v := by
    have h1 := u.isLt
    have h2 := v.isLt
    simp only [mem_roots, partner, ne_eq, Fin.ext_iff, val_pairPerm, SplitBC.size] at h1 h2 ⊢
    split_ifs <;> omega

end Pairing

section MonomialRoots

variable {m : ℕ} {K : Type u} [Field K]

/-- A monomial isometry of a monomial Gram matrix commutes with the Gram permutation. -/
theorem perm_comm_of_isometry (p π : Equiv.Perm (Coord m)) (γ c : Coord m → Kˣ)
    (hT : (monomial π c : Matrix (Coord m) (Coord m) K)ᵀ *
      (monomial p γ : Matrix (Coord m) (Coord m) K) * monomial π c = monomial p γ)
    (y : Coord m) : π (p y) = p (π y) := by
  have h := congrFun (congrFun hT (p y)) y
  rw [transpose_mul_monomial_mul_apply, Finset.sum_eq_single (π y)] at h
  · simp only [monomial_apply] at h
    by_contra hne
    have hne' : ¬ p (π y) = π (p y) := fun e => hne e.symm
    simp only [hne', ↓reduceIte, zero_mul] at h
    exact (γ y).ne_zero h.symm
  · intro l _ hl
    simp [monomial_apply, hl]
  · simp

variable {p : Equiv.Perm (Coord m)} (hp : IsRootPairing m p) (π : Equiv.Perm (Coord m))
  (hπ : ∀ y, π (p y) = p (π y))
include hp hπ

theorem mem_roots_image (q : roots m) :
    (π q.1.1, π q.1.2) ∈ roots m ∨ partner m p (π q.1.1, π q.1.2) ∈ roots m := by
  obtain ⟨h1, h2, h3⟩ := (hp.mem_or_mem q.1.1 q.1.2).mp (Or.inl q.2)
  apply (hp.mem_or_mem _ _).mpr
  refine ⟨fun e => h1 (π.injective e), fun e => h2 (π.injective (e.trans (hπ _).symm)),
    fun ⟨e1, e2⟩ => h3 ⟨π.injective ((hπ _).trans e1), π.injective ((hπ _).trans e2)⟩⟩

omit hp hπ in
variable (p) in
open Classical in
/-- The position of `roots m` carrying the image of the root vector at `q` under a monomial
matrix of permutation `π`: `(π u, π v)` if it lies in `roots m`, its partner otherwise. -/
def rootImage (h : ∀ q : roots m, (π q.1.1, π q.1.2) ∈ roots m ∨
    partner m p (π q.1.1, π q.1.2) ∈ roots m) (q : roots m) : roots m :=
  if hq : (π q.1.1, π q.1.2) ∈ roots m then ⟨_, hq⟩ else ⟨_, (h q).resolve_left hq⟩

theorem rootImage_injective :
    Function.Injective (rootImage p π (mem_roots_image hp π hπ)) := by
  intro q₁ q₂ h
  have hv := congrArg Subtype.val h
  unfold rootImage at hv
  split_ifs at hv with h₁ h₂ h₂ <;> simp only [partner, Prod.mk.injEq] at hv
  · exact Subtype.ext (Prod.ext (π.injective hv.1) (π.injective hv.2))
  · rw [← hπ, ← hπ] at hv
    have e : q₁.1 = partner m p q₂.1 :=
      Prod.ext (π.injective hv.1) (π.injective hv.2)
    exact absurd (e ▸ q₁.2) (hp.not_mem _ q₂.2)
  · rw [← hπ, ← hπ] at hv
    have e : q₂.1 = partner m p q₁.1 :=
      Prod.ext (π.injective hv.1.symm) (π.injective hv.2.symm)
    exact absurd (e ▸ q₂.2) (hp.not_mem _ q₁.2)
  · exact Subtype.ext (Prod.ext (π.injective (p.injective hv.2))
      (π.injective (p.injective hv.1)))

/-- The bijection of `roots m` induced by a monomial matrix of permutation `π`. -/
def rootEquiv : roots m ≃ roots m :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (rootImage_injective hp π hπ))

omit hp hπ in
variable (p) in
open Classical in
/-- The scalar of the image of the root vector at `q`: `c_u / c_v` when `(π u, π v)` lies in
`roots m`, multiplied by `-γ_{v'} / γ_{u'}` for the partner `(u', v')` otherwise. -/
def rootScalar (h : ∀ q : roots m, (π q.1.1, π q.1.2) ∈ roots m ∨
    partner m p (π q.1.1, π q.1.2) ∈ roots m) (c γ : Coord m → Kˣ) (q : roots m) : K :=
  (c q.1.1 : K) * (((c q.1.2)⁻¹ : Kˣ) : K) *
    (if (π q.1.1, π q.1.2) ∈ roots m then 1 else
      -((γ (rootImage p π h q).1.2 : K) * (((γ (rootImage p π h q).1.1)⁻¹ : Kˣ) : K)))

omit hπ in
/-- **Root vectors under a monomial isometry.** If `T = monomial π c` preserves the monomial
Gram matrix `J = monomial p γ` with `IsRootPairing m p` and `γ` constant on the orbits of
`p`, then `T skew_J (E_q) T⁻¹` is a multiple of `skew_J` applied to the matrix unit at the
image position. -/
theorem monomial_conj_skew_root (γ : Coord m → Kˣ) (hγ : ∀ x, γ (p x) = γ x)
    (c : Coord m → Kˣ)
    (hT : (monomial π c : Matrix (Coord m) (Coord m) K)ᵀ *
      (monomial p γ : Matrix (Coord m) (Coord m) K) * monomial π c = monomial p γ)
    (q : roots m) :
    let h := mem_roots_image hp π (perm_comm_of_isometry p π γ c hT)
    (monomial π c : Matrix (Coord m) (Coord m) K) *
        skew m (monomial p γ) (Matrix.single q.1.1 q.1.2 1) *
          (((monomial π c)⁻¹ : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K) =
      rootScalar p π h c γ q •
        skew m (monomial p γ) (Matrix.single (rootImage p π h q).1.1
          (rootImage p π h q).1.2 1) := by
  intro h
  rw [conj_skew m (monomial π c) (monomial p γ) (monomial p γ) hT, monomial_conj_single,
    skew_smul]
  unfold rootScalar
  by_cases hq : (π q.1.1, π q.1.2) ∈ roots m
  · simp only [rootImage, hq, ↓reduceDIte, ↓reduceIte, mul_one]
  · simp only [rootImage, hq, ↓reduceDIte, ↓reduceIte, partner]
    have e := skew_monomial_partner m p γ hp.invol hγ (p (π q.1.2)) (p (π q.1.1))
    rw [hp.invol, hp.invol] at e
    rw [e, smul_smul]

end MonomialRoots

section SignedMonomial

variable {N : ℕ} {L : Type u} [Field L]

theorem monomial_mul_monomial (σ τ : Equiv.Perm (Fin N)) (c e : Fin N → Lˣ) :
    (monomial σ c : GeneralLinear N L) * monomial τ e =
      monomial (σ * τ) (fun z => c (τ z) * e z) := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, Matrix.mul_apply, monomial_apply (σ * τ),
    show (σ * τ) j = σ (τ j) from rfl, Finset.sum_eq_single (τ j)]
  · simp only [monomial_apply, ↓reduceIte, Units.val_mul]
    split_ifs <;> simp
  · intro b _ hb
    simp [monomial_apply, hb]
  · simp

theorem monomial_inv_eq (σ : Equiv.Perm (Fin N)) (c : Fin N → Lˣ) :
    (monomial σ c : GeneralLinear N L)⁻¹ = monomial σ⁻¹ (fun y => (c (σ⁻¹ y))⁻¹) := by
  apply Units.ext
  ext i j
  rw [monomial_inv_apply, monomial_apply]
  by_cases h : j = σ i
  · subst h
    simp
  · have h' : ¬ i = σ.symm j := fun e => h (by rw [e, Equiv.apply_symm_apply])
    simp [h, h']

/-- An invertible matrix is a signed monomial matrix: a monomial matrix whose nonzero entries
square to `1`. -/
def IsSignedMonomial (T : GeneralLinear N L) : Prop :=
  ∃ (π : Equiv.Perm (Fin N)) (c : Fin N → Lˣ), T = monomial π c ∧ ∀ y, (c y : L) ^ 2 = 1

theorem IsSignedMonomial.mul {T T' : GeneralLinear N L} (h : IsSignedMonomial T)
    (h' : IsSignedMonomial T') : IsSignedMonomial (T * T') := by
  obtain ⟨π, c, rfl, hc⟩ := h
  obtain ⟨π', c', rfl, hc'⟩ := h'
  exact ⟨_, _, monomial_mul_monomial π π' c c', fun y => by simp [mul_pow, hc, hc']⟩

theorem IsSignedMonomial.inv {T : GeneralLinear N L} (h : IsSignedMonomial T) :
    IsSignedMonomial T⁻¹ := by
  obtain ⟨π, c, rfl, hc⟩ := h
  exact ⟨_, _, monomial_inv_eq π c, fun y => by simp [inv_pow, hc]⟩

/-- Conjugating an isometry `g` of `G` by `W` gives an isometry of `J = Wᵀ G W`. -/
theorem conj_isometry (W Wi G g : Matrix (Fin N) (Fin N) L) (hB : W * Wi = 1)
    (hg : gᵀ * G * g = G) :
    (Wi * g * W)ᵀ * (Wᵀ * G * W) * (Wi * g * W) = Wᵀ * G * W := by
  have hA : Wiᵀ * Wᵀ = 1 := by
    rw [← Matrix.transpose_mul, hB, Matrix.transpose_one]
  calc _ = Wᵀ * gᵀ * (Wiᵀ * Wᵀ) * G * (W * Wi) * g * W := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Wᵀ * (gᵀ * G * g) * W := by
        rw [hA, hB]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [hg]

end SignedMonomial

section SplitRoots

variable {m : ℕ} {K : Type u} [Field K]

theorem rootScalar_one_sq {p π : Equiv.Perm (Coord m)}
    (h : ∀ q : roots m, (π q.1.1, π q.1.2) ∈ roots m ∨
      partner m p (π q.1.1, π q.1.2) ∈ roots m) (c : Coord m → Kˣ)
    (hc : ∀ y, (c y : K) ^ 2 = 1) (q : roots m) : rootScalar p π h c 1 q ^ 2 = 1 := by
  unfold rootScalar
  have hu := hc q.1.1
  have hv := hc q.1.2
  split_ifs <;> simp [mul_pow, inv_pow, hu, hv]

variable [NeZero (2 : K)]

/-- **Split root vectors under a signed monomial conjugate.** Let `w² = d`, `g` an isometry
of `gramUnit m d` such that `W⁻¹ g W` is a signed monomial matrix for `W = wingBasis m w`.
Then `g` permutes the root vectors `splitRootVector m w` up to signs. -/
theorem split_rootVector_conj {d : Kˣ} {w : K} (hw : w ≠ 0) (hd : w ^ 2 = d)
    (g : GeneralLinear (SplitBC.size .sp (m + 1)) K)
    (hg : (g : Matrix (Coord m) (Coord m) K)ᵀ * (gramUnit m d : Matrix (Coord m) (Coord m) K) *
      (g : Matrix (Coord m) (Coord m) K) = (gramUnit m d : Matrix (Coord m) (Coord m) K))
    (hT : IsSignedMonomial ((wingBasis m w hw)⁻¹ * g * wingBasis m w hw)) :
    ∃ (σ : roots m ≃ roots m) (ε : roots m → K), (∀ q, ε q ^ 2 = 1) ∧
      ∀ q : roots m, (g : Matrix (Coord m) (Coord m) K) * splitRootVector m w hw q.1 *
        ((g⁻¹ : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K) =
          ε q • splitRootVector m w hw (σ q).1 := by
  obtain ⟨π, c, hT, hc⟩ := hT
  have hiso : (monomial π c : Matrix (Coord m) (Coord m) K)ᵀ *
      ((monomial Fin.revPerm 1 : GeneralLinear (SplitBC.size .sp (m + 1)) K) :
        Matrix (Coord m) (Coord m) K) *
        (monomial π c : Matrix (Coord m) (Coord m) K) =
        ((monomial Fin.revPerm 1 : GeneralLinear (SplitBC.size .sp (m + 1)) K) :
        Matrix (Coord m) (Coord m) K) := by
    have h := conj_isometry _ _ _ _ (Units.mul_inv (wingBasis m w hw)) hg
    rw [wingBasis_transpose_mul_mul (m := m) hw hd, ← Units.val_mul, ← Units.val_mul, hT] at h
    exact h
  have hπ := perm_comm_of_isometry Fin.revPerm π 1 c hiso
  refine ⟨rootEquiv (isRootPairing_rev m) π hπ,
    rootScalar Fin.revPerm π (mem_roots_image (isRootPairing_rev m) π hπ) c 1,
    fun q => rootScalar_one_sq _ c hc q, fun q => ?_⟩
  have key := monomial_conj_skew_root (isRootPairing_rev m) π 1 (fun _ => rfl) c hiso q
  have e1 : g = wingBasis m w hw * monomial π c * (wingBasis m w hw)⁻¹ := by
    rw [← hT]; group
  have e2 : g⁻¹ = wingBasis m w hw * (monomial π c)⁻¹ * (wingBasis m w hw)⁻¹ := by
    rw [e1]; group
  calc (g : Matrix (Coord m) (Coord m) K) * splitRootVector m w hw q.1 *
        ((g⁻¹ : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K)
      = (wingBasis m w hw : Matrix (Coord m) (Coord m) K) *
          ((monomial π c : Matrix (Coord m) (Coord m) K) *
            skew m (monomial Fin.revPerm 1) (Matrix.single q.1.1 q.1.2 1) *
            (((monomial π c)⁻¹ : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K)) *
          (((wingBasis m w hw)⁻¹ : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K) := by
        rw [e2, e1]
        simp only [splitRootVector, splitGram, Units.val_mul, Matrix.mul_assoc,
          Units.inv_mul_cancel_left]
    _ = _ := by
        rw [key, Matrix.mul_smul, Matrix.smul_mul]
        rfl

end SplitRoots

section Chart

open ClassicalTits ClassicalTits.Even

variable {m : ℕ} {F : Type u} [Field F] [CharZero F] {K : Type v} [Field K] [CharZero K]
  [Algebra F K]

omit [CharZero F] [CharZero K] in
theorem glMap_injective :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := Coord m) (algebraMap F K)) :=
  fun _ _ h => Units.ext (Matrix.map_injective (algebraMap F K).injective (congrArg Units.val h))

theorem coeff_sq (a : Signed (m + 1)) (y : Coord m) : (coeff .even F a y) ^ 2 = 1 := by
  have h := Chart.paired (F := F) a y
  have h2 : coeff .even F a (Fin.rev y) = coeff .even F a y := Chart.coeff_rev a y
  rw [h2] at h
  rw [sq]
  exact h

theorem isSignedMonomial_N (a : Signed (m + 1)) : IsSignedMonomial (Chart.N F a) :=
  ⟨_, _, rfl, fun y => coeff_sq a y⟩

omit [CharZero F] in
theorem isSignedMonomial_swap : IsSignedMonomial (swapMatrix m : GeneralLinear _ F) :=
  ⟨_, _, rfl, fun y => by simp⟩

theorem Q_mid {a : Signed (m + 1)} (hp : a.perm (Fin.last m) = Fin.last m)
    (hf : a.flip (Fin.last m) = false) : Chart.Q a (mid m) = mid m := by
  change Chart.Q a (Chart.L (Fin.last m)) = Chart.L (Fin.last m)
  rw [Chart.Q_left, hf, hp]
  rfl

theorem Q_mid' {a : Signed (m + 1)} (hp : a.perm (Fin.last m) = Fin.last m)
    (hf : a.flip (Fin.last m) = false) : Chart.Q a (mid' m) = mid' m := by
  rw [← rev_mid, Chart.Q_rev, Q_mid hp hf]

variable {d : Fˣ} {r : K} (hr : r ^ 2 = algebraMap F K d) (a : Signed (m + 1))
  (g : GeneralLinear (SplitBC.size .sp (m + 1)) F)
  (hread : Matrix.GeneralLinearGroup.map (algebraMap F K) g * splitting m d r hr =
    splitting m d r hr * Chart.N K a)
include hread

/-- If `w ∈ F` maps to the square root `r` of `d`, the conjugate `W_w⁻¹ g W_w` is the Tits
matrix `N_a`. -/
theorem split_conj_eq {w : F} (hw : w ≠ 0) (he : algebraMap F K w = r) :
    (wingBasis m w hw)⁻¹ * g * wingBasis m w hw = Chart.N F a := by
  apply glMap_injective (K := K)
  rw [map_mul, map_mul, map_inv, Chart.map_wing m K hw (root_ne_zero hr) he, Chart.map_N K a,
    mul_assoc]
  rw [show Matrix.GeneralLinearGroup.map (algebraMap F K) g * wingBasis m r (root_ne_zero hr) =
    wingBasis m r (root_ne_zero hr) * Chart.N K a from hread, inv_mul_cancel_left]

/-- **The split case.** For a square root `w ∈ F` of `d`, the conjugate `W_w⁻¹ g W_w` is a
signed monomial matrix. -/
theorem split_isSignedMonomial {w : F} (hw : w ≠ 0) (hd : w ^ 2 = d) :
    IsSignedMonomial ((wingBasis m w hw)⁻¹ * g * wingBasis m w hw) := by
  have h2 : (algebraMap F K w) ^ 2 = r ^ 2 := by rw [← map_pow, hd, hr]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with he | he
  · rw [split_conj_eq hr a g hread hw he]
    exact isSignedMonomial_N a
  · have he' : algebraMap F K (-w) = r := by rw [map_neg, he, neg_neg]
    have h1 := split_conj_eq hr a g hread (neg_ne_zero.mpr hw) he'
    rw [EvenOrthogonal.MatrixModel.wingBasis_neg w hw] at h1
    have e : (wingBasis m w hw)⁻¹ * g * wingBasis m w hw =
        swapMatrix m * Chart.N F a * (swapMatrix m)⁻¹ := by
      rw [← h1]; group
    rw [e]
    exact (isSignedMonomial_swap.mul (isSignedMonomial_N a)).mul isSignedMonomial_swap.inv

end Chart

section BinaryMonomial

variable {m : ℕ} {L : Type u} [Field L]

/-- A signed monomial matrix whose permutation fixes the two coordinates `mid m`, `mid' m` of
the binary plane. -/
def IsBinaryMonomial (T : GeneralLinear (SplitBC.size .sp (m + 1)) L) : Prop :=
  ∃ (π : Equiv.Perm (Coord m)) (c : Coord m → Lˣ), T = monomial π c ∧
    (∀ y, (c y : L) ^ 2 = 1) ∧ π (mid m) = mid m ∧ π (mid' m) = mid' m

theorem IsBinaryMonomial.mul {T T' : GeneralLinear (SplitBC.size .sp (m + 1)) L}
    (h : IsBinaryMonomial T) (h' : IsBinaryMonomial T') : IsBinaryMonomial (T * T') := by
  obtain ⟨π, c, rfl, hc, h1, h2⟩ := h
  obtain ⟨π', c', rfl, hc', h1', h2'⟩ := h'
  exact ⟨_, _, monomial_mul_monomial π π' c c', fun y => by simp [mul_pow, hc, hc'],
    by simp [h1, h1'], by simp [h2, h2']⟩

theorem IsBinaryMonomial.inv {T : GeneralLinear (SplitBC.size .sp (m + 1)) L}
    (h : IsBinaryMonomial T) : IsBinaryMonomial T⁻¹ := by
  obtain ⟨π, c, rfl, hc, h1, h2⟩ := h
  refine ⟨_, _, monomial_inv_eq π c, fun y => by simp [inv_pow, hc], ?_, ?_⟩
  · rw [Equiv.Perm.inv_eq_iff_eq, h1]
  · rw [Equiv.Perm.inv_eq_iff_eq, h2]

end BinaryMonomial

section Nonsplit

open ClassicalTits ClassicalTits.Even

variable {m : ℕ} {F : Type u} [Field F] [CharZero F] {K : Type v} [Field K] [CharZero K]
  [Algebra F K]

/-- The reflection `ε` of the binary plane (`-1` at `mid'`) as a monomial matrix. -/
def epsMonomial (m : ℕ) (F : Type u) [Field F] : GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  monomial 1 (fun y => if y = mid' m then -1 else 1)

omit [CharZero F] in
theorem isBinaryMonomial_eps : IsBinaryMonomial (epsMonomial m F) :=
  ⟨1, _, rfl, fun y => by split_ifs <;> simp, rfl, rfl⟩

theorem isBinaryMonomial_N {a : Signed (m + 1)} (hp : a.perm (Fin.last m) = Fin.last m)
    (hf : a.flip (Fin.last m) = false) : IsBinaryMonomial (Chart.N F a) :=
  ⟨Chart.Q a, _, rfl, fun y => coeff_sq a y, Q_mid hp hf, Q_mid' hp hf⟩

omit [CharZero F] in
theorem E_one_eq (d : Fˣ) : Chart.E m d 1 = epsMonomial m F := by
  apply Units.ext
  ext i j
  rw [Chart.E_ne one_ne_zero, epsilonMatrix, epsMonomial, monomial_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [Equiv.Perm.one_apply, ↓reduceIte]
    split_ifs <;> simp
  · have h' : ¬ i = (1 : Equiv.Perm (Coord m)) j := h
    simp only [h, h', ↓reduceIte]

omit [CharZero F] in
/-- The difference of the columns `mid` and `mid'` of `A W_r` is the column `mid'` of `A`
divided by `r`. -/
theorem wing_col_sub {r : K} (hr0 : r ≠ 0) (A : GeneralLinear (SplitBC.size .sp (m + 1)) K)
    (x : Coord m) :
    ((A * wingBasis m r hr0 : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K) x (mid m) -
      ((A * wingBasis m r hr0 : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K) x (mid' m) =
        (A : Matrix (Coord m) (Coord m) K) x (mid' m) / r := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hm := mid_ne_mid' m
  rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (mid' m)]
  · simp only [wingBasis_apply, wingMap_apply, Pi.single_apply, hm, hm.symm, ↓reduceIte]
    field_simp
    ring
  · intro k _ hk
    simp only [wingBasis_apply, wingMap_apply, Pi.single_apply]
    by_cases h : k = mid m
    · subst h
      simp only [hm, hm.symm, ↓reduceIte]
      ring
    · simp [h, hk]
  · simp

variable {d : Fˣ} {r : K} (hr : r ^ 2 = algebraMap F K d) (a : Signed (m + 1))
  (g : GeneralLinear (SplitBC.size .sp (m + 1)) F)
  (hread : Matrix.GeneralLinearGroup.map (algebraMap F K) g * splitting m d r hr =
    splitting m d r hr * Chart.N K a)
include hread

/-- **The nonsplit case.** If `d` is not a square in `F`, the matrix `g` is a signed monomial
matrix fixing the binary plane coordinates: `N_a` or `ε N_{a'}`. -/
theorem nonsplit_isBinaryMonomial (hd : ¬ ∃ w : F, w ^ 2 = d) : IsBinaryMonomial g := by
  have hr0 := root_ne_zero hr
  by_cases hp : a.perm (Fin.last m) = Fin.last m
  · by_cases hf : a.flip (Fin.last m) = false
    · have e : g = Chart.N F a := by
        apply glMap_injective (K := K)
        rw [Chart.map_N K a]
        exact mul_right_cancel (hread.trans (Chart.wing_comm hp hf hr0).symm)
      rw [e]
      exact isBinaryMonomial_N hp hf
    · have hf1 : a.flip (Fin.last m) = true := by simpa using hf
      have hp' : ((swapLast (m + 1)).comp a).perm (Fin.last m) = Fin.last m := hp
      have hf' : ((swapLast (m + 1)).comp a).flip (Fin.last m) = false := by
        simp [Signed.comp, swapLast, hf1, hp]
      have hc1 : Chart.changeLast 1 a = (swapLast (m + 1)).comp a := by
        simp [Chart.changeLast]
      have e : Chart.E m d 1 * g = Chart.N F ((swapLast (m + 1)).comp a) := by
        apply glMap_injective (K := K)
        rw [map_mul, Chart.map_N K]
        apply mul_right_cancel (b := splitting m d r hr)
        rw [mul_assoc, hread, Chart.E_read hr a 1, hc1]
        exact (Chart.wing_comm hp' hf' hr0).symm
      have e' : g = (epsMonomial m F)⁻¹ * Chart.N F ((swapLast (m + 1)).comp a) := by
        rw [← e, E_one_eq]
        group
      rw [e']
      exact isBinaryMonomial_eps.inv.mul (isBinaryMonomial_N hp' hf')
  · exfalso
    apply hd
    obtain ⟨x, hx⟩ : ∃ x, x = Chart.Q a (mid m) := ⟨_, rfl⟩
    have hlt : (a.perm (Fin.last m)).val < m :=
      lt_of_le_of_ne (Fin.le_last _) (fun h => hp (Fin.ext h))
    have hxB : x ≠ mid m ∧ x ≠ mid' m := by
      have hq : x = if a.flip (Fin.last m) then (Chart.L (a.perm (Fin.last m))).rev
          else Chart.L (a.perm (Fin.last m)) := by
        rw [hx]
        exact Chart.Q_left a (Fin.last m)
      have hL : (Chart.L (a.perm (Fin.last m)) : Coord m).val = (a.perm (Fin.last m)).val := rfl
      have hR := val_revPerm m (Chart.L (a.perm (Fin.last m)))
      rw [Fin.revPerm_apply] at hR
      rw [hq]
      split_ifs
      · simp only [ne_eq, Fin.ext_iff, val_mid, val_mid', hR, hL]
        omega
      · simp only [ne_eq, Fin.ext_iff, val_mid, val_mid', hL]
        omega
    have hQ' : Chart.Q a (mid' m) ≠ x := fun h =>
      mid_ne_mid' m ((Chart.Q a).injective (hx ▸ h).symm)
    have hsx : ∀ y, (wingBasis m r hr0 : Matrix (Coord m) (Coord m) K) x y =
        if x = y then 1 else 0 := by
      intro y
      simp only [wingBasis_apply, wingMap_apply, hxB.1, hxB.2, ↓reduceIte, Pi.single_apply]
    have hread' : Matrix.GeneralLinearGroup.map (algebraMap F K) g * wingBasis m r hr0 =
        wingBasis m r hr0 * Chart.N K a := hread
    have hdiff := wing_col_sub hr0 (Matrix.GeneralLinearGroup.map (algebraMap F K) g) x
    rw [hread', Chart.mul_N, Chart.mul_N, ← hx, hsx, hsx, if_pos rfl, if_neg hQ'.symm,
      zero_mul, sub_zero, one_mul, Matrix.GeneralLinearGroup.map_apply] at hdiff
    have hN : algebraMap F K (coeff .even F a (mid m)) = coeff .even K a (mid m) := by
      have h := congrArg (fun A : GeneralLinear (SplitBC.size .sp (m + 1)) K =>
        (A : Matrix (Coord m) (Coord m) K) x (mid m)) (Chart.map_N (F := F) K a)
      simp only [Matrix.GeneralLinearGroup.map_apply, Chart.N_apply, ← hx, ↓reduceIte] at h
      exact h
    have hc0 : coeff .even F a (mid m) ≠ 0 := by
      intro h0
      have h1 := coeff_sq (F := F) a (mid m)
      rw [h0] at h1
      simp at h1
    have hcK : coeff .even K a (mid m) ≠ 0 := by
      rw [← hN]
      exact (map_ne_zero _).mpr hc0
    have hG : algebraMap F K ((g : Matrix (Coord m) (Coord m) F) x (mid' m)) =
        r * coeff .even K a (mid m) := by
      rw [← (eq_div_iff hr0).mp hdiff, mul_comm]
    refine ⟨(g : Matrix (Coord m) (Coord m) F) x (mid' m) / coeff .even F a (mid m), ?_⟩
    apply (algebraMap F K).injective
    rw [map_pow, map_div₀, hG, hN, mul_div_assoc, div_self hcK, mul_one, hr]

end Nonsplit

section NonsplitRoots

open scoped NNReal ENNReal

variable {m : ℕ} {F : Type u} [Field F] [NeZero (2 : F)]

theorem pairPerm_mid : pairPerm m (mid m) = mid m := by
  rw [pairPerm_apply, rev_mid, Equiv.swap_apply_right]

theorem pairPerm_mid' : pairPerm m (mid' m) = mid' m := by
  rw [pairPerm_apply, rev_mid', Equiv.swap_apply_left]

/-- A function on the coordinates that is constant off the binary plane is invariant under a
permutation fixing `mid m` and `mid' m`. -/
theorem comp_perm_of_binary {β : Type*} {φ : Coord m → β}
    (hφ : ∀ x y, ¬(x = mid m ∨ x = mid' m) → ¬(y = mid m ∨ y = mid' m) → φ x = φ y)
    {π : Equiv.Perm (Coord m)} (h1 : π (mid m) = mid m) (h2 : π (mid' m) = mid' m)
    (x : Coord m) : φ (π x) = φ x := by
  by_cases hx : x = mid m ∨ x = mid' m
  · rcases hx with rfl | rfl
    · rw [h1]
    · rw [h2]
  · apply hφ _ _ _ hx
    rintro (h | h)
    · exact hx (Or.inl (π.injective (h.trans h1.symm)))
    · exact hx (Or.inr (π.injective (h.trans h2.symm)))

theorem gramCoeff_of_not_bin (d : Fˣ) {x : Coord m} (hx : ¬(x = mid m ∨ x = mid' m)) :
    gramCoeff m d x = 1 := by
  simp only [not_or] at hx
  simp [gramCoeff, hx.1, hx.2]

theorem gramCoeff_pair (d : Fˣ) (x : Coord m) :
    gramCoeff m d (pairPerm m x) = gramCoeff m d x := by
  by_cases h1 : x = mid m
  · rw [h1, pairPerm_mid]
  by_cases h2 : x = mid' m
  · rw [h2, pairPerm_mid']
  rw [pairPerm_of_ne h1 h2]
  have h1' : x.rev ≠ mid m := fun e => h2 (by rw [← rev_mid, ← e, Fin.rev_rev])
  have h2' : x.rev ≠ mid' m := fun e => h1 (by rw [← rev_mid', ← e, Fin.rev_rev])
  simp [gramCoeff, h1, h2, h1', h2']

/-- **Rational root vectors under a binary monomial isometry.** An isometry `g` of
`gramUnit m d` that is a signed monomial matrix fixing the binary plane coordinates permutes
the rational root vectors up to the scalars `rootScalar`. -/
theorem nonsplit_rootVector_conj {d : Fˣ} (π : Equiv.Perm (Coord m)) (c : Coord m → Fˣ)
    (hg : (monomial π c : Matrix (Coord m) (Coord m) F)ᵀ *
      (gramUnit m d : Matrix (Coord m) (Coord m) F) * (monomial π c : Matrix (Coord m) (Coord m) F) =
        (gramUnit m d : Matrix (Coord m) (Coord m) F)) (q : roots m) :
    let hπ := perm_comm_of_isometry (pairPerm m) π (gramCoeff m d) c hg
    (monomial π c : Matrix (Coord m) (Coord m) F) * rootVector m d q.1 *
        (((monomial π c)⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) =
      rootScalar (pairPerm m) π (mem_roots_image (isRootPairing_pair m) π hπ) c (gramCoeff m d) q •
        rootVector m d (rootEquiv (isRootPairing_pair m) π hπ q).1 :=
  monomial_conj_skew_root (isRootPairing_pair m) π (gramCoeff m d) (gramCoeff_pair d) c hg q

/-! The product condition in the nonsplit case. -/

variable (m) (v : F →*₀ ℝ≥0) (d : Fˣ)

/-- The weight `|4d|^{1/4}` at the binary plane coordinates and `1` elsewhere; the factor of a
position `(u, w)` is `binWeight u / binWeight w`. -/
def binWeight (x : Coord m) : ℝ≥0 :=
  if x = mid m ∨ x = mid' m then v (4 * d.val) ^ ((4 : ℝ)⁻¹) else 1

/-- `binWeight² / |γ|` for the Gram coefficients `γ = gramCoeff m d`. -/
def binPhi (x : Coord m) : ℝ≥0 := binWeight m v d x ^ 2 / v (gramCoeff m d x)

/-- The ratio of a position `q` under a monomial matrix of permutation `π`: `1` when the image
`(π u, π w)` lies in `roots m`, `binPhi u / binPhi w` otherwise. -/
def binRatio (π : Equiv.Perm (Coord m)) (q : roots m) : ℝ≥0 :=
  if (π q.1.1, π q.1.2) ∈ roots m then 1 else binPhi m v d q.1.1 / binPhi m v d q.1.2

variable {m v d}

theorem four_ne_zero' : (4 : F) * d.val ≠ 0 := by
  refine mul_ne_zero ?_ d.ne_zero
  rw [show (4 : F) = 2 * 2 by norm_num]
  exact mul_ne_zero two_ne_zero two_ne_zero

omit [NeZero (2 : F)] in
theorem v_neg (x : F) : v (-x) = v x := by
  have h : v (-1) ^ 2 = 1 ^ 2 := by rw [← map_pow, neg_one_sq, map_one, one_pow]
  have h1 : v (-1) = 1 := (pow_left_inj₀ zero_le zero_le_one two_ne_zero).mp h
  rw [neg_eq_neg_one_mul, map_mul, h1, one_mul]

omit [NeZero (2 : F)] in
theorem v_unit_sq {a : Fˣ} (ha : (a : F) ^ 2 = 1) : v a = 1 := by
  have h : v a ^ 2 = 1 ^ 2 := by rw [← map_pow, ha, map_one, one_pow]
  exact (pow_left_inj₀ zero_le zero_le_one two_ne_zero).mp h

theorem binWeight_ne_zero (x : Coord m) : binWeight m v d x ≠ 0 := by
  unfold binWeight
  split_ifs
  · exact (NNReal.rpow_pos (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr four_ne_zero'))).ne'
  · exact one_ne_zero

theorem v_gramCoeff_ne_zero (x : Coord m) : v (gramCoeff m d x) ≠ 0 :=
  (map_ne_zero v).mpr (gramCoeff m d x).ne_zero

omit [NeZero (2 : F)] in
theorem binWeight_binary (x y : Coord m) (hx : ¬(x = mid m ∨ x = mid' m))
    (hy : ¬(y = mid m ∨ y = mid' m)) : binWeight m v d x = binWeight m v d y := by
  simp only [binWeight, hx, hy, ↓reduceIte]

theorem vgram_binary (x y : Coord m) (hx : ¬(x = mid m ∨ x = mid' m))
    (hy : ¬(y = mid m ∨ y = mid' m)) : v (gramCoeff m d x) = v (gramCoeff m d y) := by
  rw [gramCoeff_of_not_bin d hx, gramCoeff_of_not_bin d hy]

theorem binPhi_of_not_bin {x : Coord m} (hx : ¬(x = mid m ∨ x = mid' m)) :
    binPhi m v d x = 1 := by
  simp only [binPhi, binWeight, hx, ↓reduceIte, gramCoeff_of_not_bin d hx, Units.val_one,
    map_one, one_pow, div_one]

theorem binPhi_mul : binPhi m v d (mid m) * binPhi m v d (mid' m) = 1 := by
  have hm := mid_ne_mid' m
  have h4 := (map_ne_zero v).mpr (four_ne_zero' (d := d))
  have hw : (v (4 * d.val) ^ ((4 : ℝ)⁻¹)) ^ 2 * (v (4 * d.val) ^ ((4 : ℝ)⁻¹)) ^ 2 =
      v (4 * d.val) := by
    rw [← mul_pow, ← NNReal.rpow_add h4, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    norm_num
  have hg : v (gramCoeff m d (mid m)) * v (gramCoeff m d (mid' m)) = v (4 * d.val) := by
    simp only [gramCoeff, ↓reduceIte, hm.symm, Units.val_neg, Units.val_mul, Units.val_mk0]
    rw [v_neg, ← map_mul]
    congr 1
    ring
  simp only [binPhi, binWeight, true_or, or_true, ↓reduceIte]
  rw [div_mul_div_comm, hw, hg, div_self h4]

section RootRatio

variable {π : Equiv.Perm (Coord m)} (h1 : π (mid m) = mid m) (h2 : π (mid' m) = mid' m)
include h1 h2

omit [NeZero (2 : F)] in
theorem binWeight_perm (x : Coord m) : binWeight m v d (π x) = binWeight m v d x :=
  comp_perm_of_binary binWeight_binary h1 h2 x

theorem vgram_perm (x : Coord m) : v (gramCoeff m d (π x)) = v (gramCoeff m d x) :=
  comp_perm_of_binary (φ := fun y => v (gramCoeff m d y)) vgram_binary h1 h2 x

omit h1 h2 in
omit [NeZero (2 : F)] in
theorem binWeight_pair (x : Coord m) : binWeight m v d (pairPerm m x) = binWeight m v d x :=
  comp_perm_of_binary binWeight_binary pairPerm_mid pairPerm_mid' x

omit h1 h2 in
theorem vgram_pair (x : Coord m) : v (gramCoeff m d (pairPerm m x)) = v (gramCoeff m d x) := by
  rw [gramCoeff_pair]

/-- **The factor of one position.** For a binary monomial isometry with permutation `π` and
entries `c`, the factor of `q` times the inverse absolute value of its scalar is the factor of
its image times `binRatio`. -/
theorem root_ratio (hπ : ∀ y, π (pairPerm m y) = pairPerm m (π y)) (c : Coord m → Fˣ)
    (hc : ∀ y, (c y : F) ^ 2 = 1) (q : roots m) :
    binWeight m v d q.1.1 / binWeight m v d q.1.2 *
        (v (rootScalar (pairPerm m) π (mem_roots_image (isRootPairing_pair m) π hπ) c
          (gramCoeff m d) q))⁻¹ =
      binWeight m v d (rootEquiv (isRootPairing_pair m) π hπ q).1.1 /
        binWeight m v d (rootEquiv (isRootPairing_pair m) π hπ q).1.2 *
          binRatio m v d π q := by
  have hw := binWeight_ne_zero (m := m) (v := v) (d := d)
  have hg := v_gramCoeff_ne_zero (m := m) (v := v) (d := d)
  change _ = binWeight m v d (rootImage _ π (mem_roots_image (isRootPairing_pair m) π hπ) q).1.1 /
    binWeight m v d (rootImage _ π (mem_roots_image (isRootPairing_pair m) π hπ) q).1.2 * _
  unfold rootScalar binRatio
  by_cases hq : (π q.1.1, π q.1.2) ∈ roots m
  · simp only [rootImage, hq, ↓reduceDIte, ↓reduceIte, mul_one, map_mul,
      Units.val_inv_eq_inv_val, map_inv₀, v_unit_sq (hc _), inv_one, binWeight_perm h1 h2]
  · simp only [rootImage, hq, ↓reduceDIte, ↓reduceIte, partner, map_mul, v_neg,
      Units.val_inv_eq_inv_val, map_inv₀, v_unit_sq (hc _), inv_one, one_mul,
      binWeight_pair, binWeight_perm h1 h2, vgram_pair, vgram_perm h1 h2, binPhi]
    have a1 := hw q.1.1
    have a2 := hw q.1.2
    have b1 := hg q.1.1
    have b2 := hg q.1.2
    field_simp

end RootRatio

/-- The exchange of the two binary plane coordinates. -/
def binSwap (m : ℕ) : Equiv.Perm (Coord m) := Equiv.swap (mid m) (mid' m)

theorem val_binSwap (y : Coord m) : (binSwap m y).val =
    if y.val = m then m + 1 else if y.val = m + 1 then m else y.val := by
  unfold binSwap
  by_cases h1 : y = mid m
  · subst h1
    simp [val_mid, val_mid']
  by_cases h2 : y = mid' m
  · subst h2
    simp [val_mid, val_mid']
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h1' : y.val ≠ m := fun h => h1 (Fin.ext h)
  have h2' : y.val ≠ m + 1 := fun h => h2 (Fin.ext h)
  simp [h1', h2']

variable (m) in
/-- The partner of a position of `roots m` across the binary plane: the binary coordinate of
`q`, if any, is exchanged. -/
def rootPair (q : Coord m × Coord m) : Coord m × Coord m :=
  if q.2 = mid m ∨ q.2 = mid' m then (q.1, binSwap m q.2) else (binSwap m q.1, q.2)

theorem bin_iff (y : Coord m) : (y = mid m ∨ y = mid' m) ↔ (y.val = m ∨ y.val = m + 1) := by
  simp only [Fin.ext_iff, val_mid, val_mid']

theorem rootPair_mem {q : Coord m × Coord m} (hq : q ∈ roots m) : rootPair m q ∈ roots m := by
  rw [mem_roots] at hq ⊢
  have a1 := coord_lt m q.1
  have a2 := coord_lt m q.2
  have s1 := val_binSwap q.1
  have s2 := val_binSwap q.2
  simp only [ne_eq, Fin.ext_iff] at hq
  unfold rootPair
  by_cases h : q.2 = mid m ∨ q.2 = mid' m
  · rw [if_pos h]
    rw [bin_iff] at h
    simp only [ne_eq, Fin.ext_iff]
    split_ifs at s1 s2 <;> omega
  · rw [if_neg h]
    rw [bin_iff] at h
    simp only [ne_eq, Fin.ext_iff]
    split_ifs at s1 s2 <;> omega

theorem not_both_bin {q : Coord m × Coord m} (hq : q ∈ roots m) :
    ¬((q.1 = mid m ∨ q.1 = mid' m) ∧ (q.2 = mid m ∨ q.2 = mid' m)) := by
  rw [mem_roots] at hq
  rw [bin_iff, bin_iff]
  simp only [ne_eq, Fin.ext_iff] at hq
  omega

theorem binSwap_bin {y : Coord m} : (binSwap m y = mid m ∨ binSwap m y = mid' m) ↔
    (y = mid m ∨ y = mid' m) := by
  rw [bin_iff, bin_iff, val_binSwap]
  split_ifs <;> omega

theorem rootPair_rootPair (q : Coord m × Coord m) : rootPair m (rootPair m q) = q := by
  unfold rootPair
  by_cases h : q.2 = mid m ∨ q.2 = mid' m
  · have h' := binSwap_bin.mpr h
    simp only [h, ↓reduceIte]
    simp only [h', ↓reduceIte]
    simp [binSwap]
  · simp only [h, ↓reduceIte, binSwap, Equiv.swap_apply_self]

theorem perm_binSwap {π : Equiv.Perm (Coord m)} (h1 : π (mid m) = mid m)
    (h2 : π (mid' m) = mid' m) (y : Coord m) : π (binSwap m y) = binSwap m (π y) := by
  unfold binSwap
  by_cases ha : y = mid m
  · subst ha
    rw [Equiv.swap_apply_left, h1, h2, Equiv.swap_apply_left]
  by_cases hb : y = mid' m
  · subst hb
    rw [Equiv.swap_apply_right, h1, h2, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne]
  · exact fun e => ha (π.injective (e.trans h1.symm))
  · exact fun e => hb (π.injective (e.trans h2.symm))

theorem perm_bin {π : Equiv.Perm (Coord m)} (h1 : π (mid m) = mid m)
    (h2 : π (mid' m) = mid' m) (y : Coord m) :
    (π y = mid m ∨ π y = mid' m) ↔ (y = mid m ∨ y = mid' m) :=
  comp_perm_of_binary (φ := fun y => (y = mid m ∨ y = mid' m))
    (fun x y hx hy => propext ⟨fun h => absurd h hx, fun h => absurd h hy⟩) h1 h2 y ▸ Iff.rfl

theorem rootPair_perm {π : Equiv.Perm (Coord m)} (h1 : π (mid m) = mid m)
    (h2 : π (mid' m) = mid' m) (q : Coord m × Coord m) :
    (π (rootPair m q).1, π (rootPair m q).2) = rootPair m (π q.1, π q.2) := by
  unfold rootPair
  by_cases h : q.2 = mid m ∨ q.2 = mid' m
  · have h' : π q.2 = mid m ∨ π q.2 = mid' m := (perm_bin h1 h2 _).mpr h
    simp only [h, h', ↓reduceIte, perm_binSwap h1 h2]
  · have h' : ¬(π q.2 = mid m ∨ π q.2 = mid' m) := fun e => h ((perm_bin h1 h2 _).mp e)
    simp only [h, h', ↓reduceIte, perm_binSwap h1 h2]

theorem rootPair_mem_iff {q : Coord m × Coord m} : rootPair m q ∈ roots m ↔ q ∈ roots m :=
  ⟨fun h => rootPair_rootPair q ▸ rootPair_mem h, rootPair_mem⟩

/-- `rootPair` as an involution of `roots m`. -/
def rootPairOn (q : roots m) : roots m := ⟨rootPair m q.1, rootPair_mem q.2⟩

theorem binPhi_swap_mul {y : Coord m} (hy : y = mid m ∨ y = mid' m) :
    binPhi m v d (binSwap m y) * binPhi m v d y = 1 := by
  rcases hy with rfl | rfl
  · rw [binSwap, Equiv.swap_apply_left, mul_comm, binPhi_mul]
  · rw [binSwap, Equiv.swap_apply_right, binPhi_mul]

theorem binRatio_pair {π : Equiv.Perm (Coord m)} (h1 : π (mid m) = mid m)
    (h2 : π (mid' m) = mid' m) (q : roots m) :
    binRatio m v d π q * binRatio m v d π (rootPairOn q) = 1 := by
  have hst : (π (rootPairOn q).1.1, π (rootPairOn q).1.2) ∈ roots m ↔
      (π q.1.1, π q.1.2) ∈ roots m := by
    change (π (rootPair m q.1).1, π (rootPair m q.1).2) ∈ roots m ↔ _
    rw [rootPair_perm h1 h2, rootPair_mem_iff]
  unfold binRatio
  by_cases hd : (π q.1.1, π q.1.2) ∈ roots m
  · simp only [hd, hst, ↓reduceIte, mul_one]
  · simp only [hd, hst, ↓reduceIte]
    have hnb := not_both_bin q.2
    change binPhi m v d q.1.1 / binPhi m v d q.1.2 *
      (binPhi m v d (rootPair m q.1).1 / binPhi m v d (rootPair m q.1).2) = 1
    unfold rootPair
    by_cases h : q.1.2 = mid m ∨ q.1.2 = mid' m
    · have h' : ¬(q.1.1 = mid m ∨ q.1.1 = mid' m) := fun e => hnb ⟨e, h⟩
      simp only [h, ↓reduceIte, binPhi_of_not_bin h', one_div, div_eq_mul_inv, one_mul]
      rw [← mul_inv, mul_comm, binPhi_swap_mul h, inv_one]
    · simp only [h, ↓reduceIte, binPhi_of_not_bin h, div_one]
      by_cases h' : q.1.1 = mid m ∨ q.1.1 = mid' m
      · rw [mul_comm, binPhi_swap_mul h']
      · rw [binPhi_of_not_bin h', binSwap, Equiv.swap_apply_of_ne_of_ne
          (fun e => h' (Or.inl e)) (fun e => h' (Or.inr e)), binPhi_of_not_bin h', mul_one]

theorem binRatio_of_fixed {π : Equiv.Perm (Coord m)} {q : roots m} (hq : rootPairOn q = q) :
    binRatio m v d π q = 1 := by
  have hq' : rootPair m q.1 = q.1 := congrArg Subtype.val hq
  have h2 : ¬(q.1.2 = mid m ∨ q.1.2 = mid' m) := by
    intro h
    unfold rootPair at hq'
    rw [if_pos h] at hq'
    have e := congrArg Prod.snd hq'
    rcases h with h | h
    · rw [h, binSwap, Equiv.swap_apply_left] at e
      exact mid_ne_mid' m e.symm
    · rw [h, binSwap, Equiv.swap_apply_right] at e
      exact mid_ne_mid' m e
  have h1 : ¬(q.1.1 = mid m ∨ q.1.1 = mid' m) := by
    intro h
    unfold rootPair at hq'
    rw [if_neg h2] at hq'
    have e := congrArg Prod.fst hq'
    rcases h with h | h
    · rw [h, binSwap, Equiv.swap_apply_left] at e
      exact mid_ne_mid' m e.symm
    · rw [h, binSwap, Equiv.swap_apply_right] at e
      exact mid_ne_mid' m e
  unfold binRatio
  split_ifs
  · rfl
  · rw [binPhi_of_not_bin h1, binPhi_of_not_bin h2, div_one]

/-- **The product of the ratios** over a set of positions closed under `rootPairOn` is `1`. -/
theorem prod_binRatio {π : Equiv.Perm (Coord m)} (h1 : π (mid m) = mid m)
    (h2 : π (mid' m) = mid' m) (S : Finset (roots m)) (hS : ∀ q ∈ S, rootPairOn q ∈ S) :
    ∏ q ∈ S, binRatio m v d π q = 1 :=
  Finset.prod_involution (fun q _ => rootPairOn q) (fun q _ => binRatio_pair h1 h2 q)
    (fun q _ h e => h (binRatio_of_fixed e)) (fun q hq => hS q hq)
    (fun q _ => Subtype.ext (rootPair_rootPair q.1))

/-- **The product condition in the nonsplit case.** Over a set of positions closed under
`rootPairOn`, the factors times the inverse absolute values of the scalars multiply to the
product of the factors of the images. -/
theorem prod_binWeight {π : Equiv.Perm (Coord m)} (h1 : π (mid m) = mid m)
    (h2 : π (mid' m) = mid' m) (hπ : ∀ y, π (pairPerm m y) = pairPerm m (π y))
    (c : Coord m → Fˣ) (hc : ∀ y, (c y : F) ^ 2 = 1) (S : Finset (roots m))
    (hS : ∀ q ∈ S, rootPairOn q ∈ S) :
    ∏ q ∈ S, binWeight m v d q.1.1 / binWeight m v d q.1.2 *
        (v (rootScalar (pairPerm m) π (mem_roots_image (isRootPairing_pair m) π hπ) c
          (gramCoeff m d) q))⁻¹ =
      ∏ q ∈ S, binWeight m v d (rootEquiv (isRootPairing_pair m) π hπ q).1.1 /
        binWeight m v d (rootEquiv (isRootPairing_pair m) π hπ q).1.2 := by
  rw [Finset.prod_congr rfl (fun q _ => root_ratio h1 h2 hπ c hc q), Finset.prod_mul_distrib,
    prod_binRatio h1 h2 S hS, mul_one]

end NonsplitRoots

section Assembly

open ClassicalTits ClassicalTits.Even
open scoped NNReal ENNReal

theorem rootScalar_ne_zero {m : ℕ} {K : Type v} [Field K] {p π : Equiv.Perm (Coord m)}
    (h : ∀ q : roots m, (π q.1.1, π q.1.2) ∈ roots m ∨
      partner m p (π q.1.1, π q.1.2) ∈ roots m) (c γ : Coord m → Kˣ) (q : roots m) :
    rootScalar p π h c γ q ≠ 0 := by
  unfold rootScalar
  refine mul_ne_zero (mul_ne_zero (c _).ne_zero (Units.ne_zero _)) ?_
  split_ifs
  · exact one_ne_zero
  · exact neg_ne_zero.mpr (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))

variable {m : ℕ} {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- The factor `binaryFactor m F d q` is the ratio `binWeight q.1 / binWeight q.2` for the
normalized absolute value of `F`. -/
theorem binaryFactor_eq (d : F.Carrierˣ) (q : Coord m × Coord m) :
    binaryFactor m F d q =
      ((binWeight m (PadicField.canonicalTopologicalData F).normalizedAbsHom d q.1 /
        binWeight m (PadicField.canonicalTopologicalData F).normalizedAbsHom d q.2 : ℝ≥0) :
          ℝ≥0∞) := by
  have ha : (PadicField.canonicalTopologicalData F).normalizedAbsHom (4 * d.val) ≠ 0 :=
    (map_ne_zero _).mpr four_ne_zero'
  have hb : (PadicField.canonicalTopologicalData F).normalizedAbsHom (4 * d.val) ^
      ((4 : ℝ)⁻¹) ≠ 0 := (NNReal.rpow_pos (pos_iff_ne_zero.mpr ha)).ne'
  unfold binaryFactor binWeight
  split_ifs <;> first
    | (exfalso; tauto)
    | simp only [div_self hb, div_one, one_div, NNReal.rpow_neg, ENNReal.coe_one]

/-- **Root vectors under a Tits-pinned isometry.** Let `g` be an isometry of `gramUnit m d`
over `F` whose image over `K`, read in the split coordinates `splitting m d r hr` of a square
root `r` of `d`, is the Tits matrix `N_a`. Then `g` permutes the root vectors
`rootVectors m F d` up to unit scalars `ε_q`, and over every set of positions that is closed
under `rootPairOn` when `d` is not a square, the factors times `|ε_q|⁻¹` multiply to the
product of the factors of the images. -/
theorem exists_rootVectors_conj_of_read {d : F.Carrierˣ} {K : Type v} [Field K] [CharZero K]
    [Algebra F.Carrier K] {r : K} (hr : r ^ 2 = algebraMap F.Carrier K d)
    (a : Signed (m + 1)) (g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)
    (hg : (g : Matrix (Coord m) (Coord m) F.Carrier)ᵀ *
      (gramUnit m d : Matrix (Coord m) (Coord m) F.Carrier) *
        (g : Matrix (Coord m) (Coord m) F.Carrier) =
          (gramUnit m d : Matrix (Coord m) (Coord m) F.Carrier))
    (hread : Matrix.GeneralLinearGroup.map (algebraMap F.Carrier K) g * splitting m d r hr =
      splitting m d r hr * Chart.N K a) :
    ∃ (σ : roots m ≃ roots m) (ε : roots m → F.Carrierˣ),
      (∀ q, (g : Matrix (Coord m) (Coord m) F.Carrier) * rootVectors m F d q *
        ((g⁻¹ : GeneralLinear _ F.Carrier) : Matrix (Coord m) (Coord m) F.Carrier) =
          (ε q : F.Carrier) • rootVectors m F d (σ q)) ∧
      ∀ S : Finset (roots m), ((¬∃ w : F.Carrier, w ^ 2 = d.val) → ∀ q ∈ S, rootPairOn q ∈ S) →
        ∏ q ∈ S, factors m F d q *
          ((((PadicField.canonicalTopologicalData F).normalizedAbsUnits (ε q) : ℝ≥0)⁻¹ :
            ℝ≥0) : ℝ≥0∞) =
        ∏ q ∈ S, factors m F d (σ q) := by
  classical
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  by_cases hsq : ∃ w : F.Carrier, w ^ 2 = d.val
  · have hw0 : hsq.choose ≠ 0 := wing_ne_zero ⟨hsq.choose, hsq.choose_spec⟩
    obtain ⟨σ, ε, hε, hX⟩ := split_rootVector_conj hw0 hsq.choose_spec g hg
      (split_isSignedMonomial hr a g hread hw0 hsq.choose_spec)
    have hε0 : ∀ q, ε q ≠ 0 := fun q h => by
      have e := hε q
      rw [h] at e
      norm_num at e
    refine ⟨σ, fun q => Units.mk0 (ε q) (hε0 q), fun q => ?_, fun S _ => ?_⟩
    · simp only [rootVectors, dif_pos hsq, Units.val_mk0]
      exact hX q
    · have hv : ∀ q, ((PadicField.canonicalTopologicalData F).normalizedAbsUnits
          (Units.mk0 (ε q) (hε0 q)) : ℝ≥0) = 1 := fun q =>
        v_unit_sq (v := (PadicField.canonicalTopologicalData F).normalizedAbsHom)
          (a := Units.mk0 (ε q) (hε0 q)) (hε q)
      simp only [factors, if_pos hsq, one_mul, hv, inv_one, ENNReal.coe_one]
  · obtain ⟨π, c, rfl, hc, h1, h2⟩ := nonsplit_isBinaryMonomial hr a g hread hsq
    have hπ := perm_comm_of_isometry (pairPerm m) π (gramCoeff m d) c hg
    refine ⟨rootEquiv (isRootPairing_pair m) π hπ, fun q => Units.mk0 _
      (rootScalar_ne_zero (mem_roots_image (isRootPairing_pair m) π hπ) c (gramCoeff m d) q),
      fun q => ?_, fun S hS => ?_⟩
    · simp only [rootVectors, dif_neg hsq, Units.val_mk0]
      exact nonsplit_rootVector_conj π c hg q
    · simp only [factors, if_neg hsq, binaryFactor_eq, ← ENNReal.coe_mul,
        ← ENNReal.ofNNReal_finsetProd]
      exact congrArg _ (prod_binWeight h1 h2 hπ c hc S (hS hsq))

variable {F}

/-- The Tits relation `read g = matrix a` in the frame `fullFrame` as an equation of
invertible matrices over `K`. -/
theorem map_mul_splitting_of_read {d : F.Carrierˣ} {K : Type v} [Field K] [CharZero K]
    [Algebra F.Carrier K] {r : K} (hr : r ^ 2 = algebraMap F.Carrier K d)
    {a : Signed (m + 1)} {g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier}
    (hread : ((splitting m d r hr)⁻¹ : GeneralLinear _ K).val *
      (g.val.map (algebraMap F.Carrier K)) * (splitting m d r hr).val =
        ClassicalTits.matrix .even K a) :
    Matrix.GeneralLinearGroup.map (algebraMap F.Carrier K) g * splitting m d r hr =
      splitting m d r hr * Chart.N K a := by
  have e : (splitting m d r hr)⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F.Carrier K) g *
      splitting m d r hr = Chart.N K a := Units.ext (hread.trans (Chart.mono_val a).symm)
  rw [← e]
  group

/-- **Root vectors under a Weyl lift of `O_{2m+2}`.** `exists_rootVectors_conj_of_read` for an
element `g` of `fullPoints m d` with `(fullFrame m d r hr).read g = matrix .even K a`. -/
theorem exists_rootVectors_conj_full {d : F.Carrierˣ} {K : Type v} [Field K] [CharZero K]
    [Algebra F.Carrier K] {r : K} (hr : r ^ 2 = algebraMap F.Carrier K d)
    (a : Signed (m + 1)) (g : fullPoints m d)
    (hread : (fullFrame m d r hr).read g = ClassicalTits.matrix .even K a) :
    ∃ (σ : roots m ≃ roots m) (ε : roots m → F.Carrierˣ),
      (∀ q, ((g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) :
        Matrix (Coord m) (Coord m) F.Carrier) *
        rootVectors m F d q *
          (((g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)⁻¹ :
            GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) :
              Matrix (Coord m) (Coord m) F.Carrier) =
          (ε q : F.Carrier) • rootVectors m F d (σ q)) ∧
      ∀ S : Finset (roots m), ((¬∃ w : F.Carrier, w ^ 2 = d.val) → ∀ q ∈ S, rootPairOn q ∈ S) →
        ∏ q ∈ S, factors m F d q *
          ((((PadicField.canonicalTopologicalData F).normalizedAbsUnits (ε q) : ℝ≥0)⁻¹ :
            ℝ≥0) : ℝ≥0∞) =
        ∏ q ∈ S, factors m F d (σ q) := by
  have hg : (g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) ∈
      UnitaryGroup.ofForm (AlgHom.id F.Carrier F.Carrier)
        (gramUnit m d : Matrix (Coord m) (Coord m) F.Carrier) := g.2
  rw [UnitaryGroup.mem_ofForm_iff] at hg
  simp only [AlgHom.coe_id, Matrix.map_id] at hg
  exact exists_rootVectors_conj_of_read F hr a g hg (map_mul_splitting_of_read hr hread)

/-- **Root vectors under a Weyl lift of `SO_{2m+2}`.** `exists_rootVectors_conj_of_read` for
an element `g` of `points m d` with `(frame m d r hr).read g = matrix .even K a`. -/
theorem exists_rootVectors_conj_special {d : F.Carrierˣ} {K : Type v} [Field K] [CharZero K]
    [Algebra F.Carrier K] {r : K} (hr : r ^ 2 = algebraMap F.Carrier K d)
    (a : Signed (m + 1)) (g : points m d)
    (hread : (frame m d r hr).read g = ClassicalTits.matrix .even K a) :
    ∃ (σ : roots m ≃ roots m) (ε : roots m → F.Carrierˣ),
      (∀ q, ((g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) :
        Matrix (Coord m) (Coord m) F.Carrier) *
        rootVectors m F d q *
          (((g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)⁻¹ :
            GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) :
              Matrix (Coord m) (Coord m) F.Carrier) =
          (ε q : F.Carrier) • rootVectors m F d (σ q)) ∧
      ∀ S : Finset (roots m), ((¬∃ w : F.Carrier, w ^ 2 = d.val) → ∀ q ∈ S, rootPairOn q ∈ S) →
        ∏ q ∈ S, factors m F d q *
          ((((PadicField.canonicalTopologicalData F).normalizedAbsUnits (ε q) : ℝ≥0)⁻¹ :
            ℝ≥0) : ℝ≥0∞) =
        ∏ q ∈ S, factors m F d (σ q) := by
  have hg := (Subgroup.mem_inf.mp g.2).1
  rw [UnitaryGroup.mem_ofForm_iff] at hg
  simp only [AlgHom.coe_id, Matrix.map_id] at hg
  exact exists_rootVectors_conj_of_read F hr a g hg (map_mul_splitting_of_read hr hread)

end Assembly

end EvenOrthogonalArthurMeasure

end Langlands.Endoscopy.GenericIntertwining
