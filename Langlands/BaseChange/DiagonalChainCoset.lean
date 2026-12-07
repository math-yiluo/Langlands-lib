import Langlands.BaseChange.BlockDiagonalCosetConstantTerm
import Langlands.BaseChange.ParahoricRotationCoset
import Langlands.BaseChange.ParabolicConjugateParahoric

/-!
# Cosets of coordinate lattice chains described by the entries

Let `F` be a nonarchimedean local field with uniformizer `ϖ`, `T > 0` and `r : Fin n → ℤ`. The
coordinate lattices `Λ_i = {v | ∀ p, v_p ≠ 0 → i ≤ r_p + T ord(v_p)}` form a chain, with
`Λ_{i+T} = ϖ Λ_i`; when `r` takes values in `[0, T)` and hits all of them, this is the Library's
`blockChain`, and for the jumps of a block shape it is Waldspurger's chain `L^α` (I 7). The set
`chainCoset hϖ T r k` of invertible matrices mapping each `Λ_i` onto `Λ_{i+k}` is cut out by
bounds on the orders of the entries of `x` and `x⁻¹`. This module proves:

* it contains the block-diagonal part of each of its parabolic elements;
* its Levi elements are the tuples of blocks lying in the cosets of the restricted chains;
* conjugation by a permutation matrix relabels the coordinates;
* for the jumps of a shift-periodic block shape it is `ζ^{ν s} J0 F (blkOf C)`;
* if it is nonempty, the number of coordinates with `r_p ≡ i (mod T)` is unchanged by `i ↦ i + k`.

The last point is Waldspurger's index argument in the proof of lemma IV 3 (i), in the form of a
determinant computation. See the paired Markdown.
-/

noncomputable section

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

namespace DiagonalChainCoset

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

/-! ### Orders of sums and products -/

section Ord

/-- The order of a sum is at least the minimum of the orders. -/
theorem min_le_ordOf_add {y z : F} (hy : y ≠ 0) (hz : z ≠ 0) (hyz : y + z ≠ 0) :
    min (ordOf hϖ y) (ordOf hϖ z) ≤ ordOf hϖ (y + z) := by
  set c := min (ordOf hϖ y) (ordOf hϖ z)
  have hπ₀ : (ϖ : F) ≠ 0 := coe_uniformizer_ne_zero hϖ
  have hmem : ∀ w : F, w ≠ 0 → c ≤ ordOf hϖ w → (ϖ : F) ^ (-c) * w ∈ 𝒪[F] := by
    intro w hw hcw
    apply mem_integer_of_ordOf_nonneg hϖ (mul_ne_zero (zpow_ne_zero _ hπ₀) hw)
    rw [ordOf_mul hϖ (zpow_ne_zero _ hπ₀) hw, ordOf_zpow]
    omega
  have h := add_mem (hmem y hy (min_le_left _ _)) (hmem z hz (min_le_right _ _))
  rw [← mul_add] at h
  have := ordOf_nonneg hϖ (mul_ne_zero (zpow_ne_zero _ hπ₀) hyz) h
  rw [ordOf_mul hϖ (zpow_ne_zero _ hπ₀) hyz, ordOf_zpow] at this
  omega

/-- An affine lower bound on the order of the nonzero terms of a finite sum holds for the sum. -/
theorem le_ordOf_sum {ι : Type*} (s : Finset ι) (f : ι → F) (a b T : ℤ) (hT : 0 ≤ T)
    (h : ∀ i ∈ s, f i ≠ 0 → a ≤ b + T * ordOf hϖ (f i)) :
    (∑ i ∈ s, f i) ≠ 0 → a ≤ b + T * ordOf hϖ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    intro hsum
    rw [Finset.sum_insert hx] at hsum ⊢
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hx' := h x (Finset.mem_insert_self x s)
    by_cases hfx : f x = 0
    · rw [hfx, zero_add] at hsum ⊢
      exact ih' hsum
    by_cases hs : ∑ i ∈ s, f i = 0
    · rw [hs, add_zero] at hsum ⊢
      exact hx' hfx
    have hmin := min_le_ordOf_add hϖ hfx hs hsum
    have hmul := mul_le_mul_of_nonneg_left hmin hT
    rcases min_choice (ordOf hϖ (f x)) (ordOf hϖ (∑ i ∈ s, f i)) with hc | hc <;>
      rw [hc] at hmul
    · linarith [hx' hfx]
    · linarith [ih' hs]

/-- The order of a finite product of nonzero elements is the sum of the orders. -/
theorem ordOf_prod {ι : Type*} (s : Finset ι) (a : ι → F) (ha : ∀ i ∈ s, a i ≠ 0) :
    ordOf hϖ (∏ i ∈ s, a i) = ∑ i ∈ s, ordOf hϖ (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordOf_zpow hϖ 0
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      ordOf_mul hϖ (ha x (Finset.mem_insert_self x s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

end Ord

/-! ### Entry bounds -/

section Bounds

variable (T : ℕ) {ι : Type*} [Fintype ι] (r : ι → ℤ)

/-- The vector `v` lies in the coordinate lattice `Λ_i` of the jumps `r` with period `T`. -/
def InStep (i : ℤ) (v : ι → F) : Prop :=
  ∀ k, v k ≠ 0 → i ≤ r k + T * ordOf hϖ (v k)

/-- The matrix `X` maps each coordinate lattice `Λ_i` into `Λ_{i+d}`, expressed by its
entries. -/
def MatBound (d : ℤ) (X : Matrix ι ι F) : Prop :=
  ∀ p q, X p q ≠ 0 → r q + d ≤ r p + T * ordOf hϖ (X p q)

/-- A matrix maps every `Λ_i` into `Λ_{i+d}` if and only if its entries satisfy the bounds. -/
theorem mapsStep_iff [DecidableEq ι] (d : ℤ) (X : Matrix ι ι F) :
    (∀ i v, InStep hϖ T r i v → InStep hϖ T r (i + d) (X *ᵥ v)) ↔ MatBound hϖ T r d X := by
  constructor
  · intro h p q hX
    have hv : InStep hϖ T r (r q) (Pi.single q 1) := by
      intro k hk
      have hkq : k = q := by
        by_contra hne
        exact hk (by simp [Pi.single_eq_of_ne hne])
      subst hkq
      simp [ordOf_one hϖ]
    have h' := h (r q) _ hv p
    rw [mulVec_single_one] at h'
    exact h' hX
  · intro hX i v hv p hp
    have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg T
    refine le_ordOf_sum hϖ Finset.univ (fun q => X p q * v q) (i + d) (r p) T hT ?_ hp
    intro q _ hq
    have hXq : X p q ≠ 0 := left_ne_zero_of_mul hq
    have hvq : v q ≠ 0 := right_ne_zero_of_mul hq
    rw [ordOf_mul hϖ hXq hvq, mul_add]
    linarith [hX p q hXq, hv q hvq]

end Bounds

/-! ### Chain cosets -/

section Coset

variable (T : ℕ) {n : ℕ} (r : Fin n → ℤ) (k : ℤ)

/-- The invertible matrices mapping each coordinate lattice `Λ_i` of the jumps `r` (period
`T`) into `Λ_{i+k}`, with inverse mapping `Λ_{i+k}` into `Λ_i`. -/
def chainCoset : Set (GeneralLinear n F) :=
  {x | MatBound hϖ T r k (x : Matrix (Fin n) (Fin n) F) ∧
    MatBound hϖ T r (-k) ((x⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)}

theorem chainCoset_eq_entrywiseSet :
    chainCoset hϖ T r k = BlockDiagonalCoset.entrywiseSet
      (fun p q => {y : F | y ≠ 0 → r q + k ≤ r p + T * ordOf hϖ y})
      (fun p q => {y : F | y ≠ 0 → r q + -k ≤ r p + T * ordOf hϖ y}) :=
  rfl

/-- **Chain cosets contain the block-diagonal parts of their parabolic elements.** -/
theorem blockDiagonalClosed_chainCoset (B : BlockShape n) :
    BlockDiagonalCoset.BlockDiagonalClosed B (chainCoset hϖ T r k) := by
  rw [chainCoset_eq_entrywiseSet]
  exact BlockDiagonalCoset.blockDiagonalClosed_entrywiseSet B _ _
    (fun _ _ h => (h rfl).elim) (fun _ _ h => (h rfl).elim)

private theorem matBound_leviEmbedding_iff (B : BlockShape n) (d : ℤ) (ℓ : B.Levi F) :
    MatBound hϖ T r d ((B.leviEmbedding F ℓ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ↔
      ∀ i, MatBound hϖ T (fun a => r (B.index i a)) d
        ((ℓ i : GeneralLinear (B.size i) F) : Matrix (Fin (B.size i)) (Fin (B.size i)) F) := by
  constructor
  · intro h i a b hab
    have h' := h (B.index i a) (B.index i b)
    rw [B.leviEmbedding_apply_same F ℓ i a b] at h'
    exact h' hab
  · intro h p q hpq
    obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective p
    obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective q
    change B.leviEmbedding F ℓ (B.index i a) (B.index j b) ≠ 0 at hpq
    change r (B.index j b) + d ≤ r (B.index i a) +
      T * ordOf hϖ (B.leviEmbedding F ℓ (B.index i a) (B.index j b))
    by_cases hij : i = j
    · subst hij
      rw [B.leviEmbedding_apply_same F ℓ i a b] at hpq ⊢
      exact h i a b hpq
    · exact (hpq (B.leviEmbedding_apply_ne F ℓ a b hij)).elim

/-- **Levi elements of a chain coset.** A block-diagonal matrix lies in the chain coset of
`r` exactly when each diagonal block lies in the chain coset of the restriction of `r` to the
coordinates of its block. -/
theorem leviEmbedding_mem_chainCoset_iff (B : BlockShape n) (ℓ : B.Levi F) :
    B.leviEmbedding F ℓ ∈ chainCoset hϖ T r k ↔
      ∀ i, ℓ i ∈ chainCoset hϖ T (fun a => r (B.index i a)) k := by
  change MatBound hϖ T r k _ ∧ MatBound hϖ T r (-k) _ ↔ ∀ i, MatBound hϖ T _ k _ ∧ _
  rw [← map_inv, matBound_leviEmbedding_iff, matBound_leviEmbedding_iff]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private theorem matBound_permutation_conj_iff (σ : Equiv.Perm (Fin n)) (d : ℤ)
    (x : GeneralLinear n F) :
    MatBound hϖ T r d ((permutation n F σ * x * (permutation n F σ)⁻¹ : GeneralLinear n F) :
        Matrix (Fin n) (Fin n) F) ↔
      MatBound hϖ T (r ∘ σ) d (x : Matrix (Fin n) (Fin n) F) := by
  have e1 : ∀ a, σ⁻¹ (σ a) = a := fun a => σ.symm_apply_apply a
  have e2 : ∀ a, σ (σ⁻¹ a) = a := fun a => σ.apply_symm_apply a
  constructor
  · intro h p q hpq
    have h' := h (σ p) (σ q)
    rw [permutation_conjugate_entry] at h'
    simp only [e1] at h'
    exact h' hpq
  · intro h p q hpq
    rw [permutation_conjugate_entry] at hpq ⊢
    have h' := h (σ⁻¹ p) (σ⁻¹ q) hpq
    simpa only [Function.comp_apply, e2] using h'

/-- **Relabelling the coordinates.** Conjugation by the permutation matrix of `σ` carries the
chain coset of `r ∘ σ` onto that of `r`. -/
theorem permutation_conj_mem_chainCoset_iff (σ : Equiv.Perm (Fin n)) (x : GeneralLinear n F) :
    permutation n F σ * x * (permutation n F σ)⁻¹ ∈ chainCoset hϖ T r k ↔
      x ∈ chainCoset hϖ T (r ∘ σ) k := by
  have hinv : (permutation n F σ * x * (permutation n F σ)⁻¹)⁻¹ =
      permutation n F σ * x⁻¹ * (permutation n F σ)⁻¹ := by
    group
  change MatBound hϖ T r k _ ∧ MatBound hϖ T r (-k) _ ↔
    MatBound hϖ T (r ∘ σ) k _ ∧ MatBound hϖ T (r ∘ σ) (-k) _
  rw [hinv, matBound_permutation_conj_iff, matBound_permutation_conj_iff]

end Coset

/-! ### Composition chains and the cosets of `ζ^{ν s}` -/

section Composition

variable {m : ℕ} (C : BlockShape (m + 1))

/-- The jumps of the composition chain of a block shape. -/
def compositionJumps : Fin (m + 1) → ℤ := fun p => ((compositionJump C p : ℕ) : ℤ)

private theorem inStep_iff_mem (i : ℤ) (v : Fin (m + 1) → F) :
    InStep hϖ C.length (compositionJumps C) i v ↔ v ∈ (compositionChain hϖ C).lattice i := by
  rw [mem_compositionChain]
  rfl

private theorem mem_endFiltration_iff (d : ℤ) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    Matrix.mulVecLin X ∈ (compositionChain hϖ C).endFiltration d ↔
      MatBound hϖ C.length (compositionJumps C) d X := by
  rw [← mapsStep_iff]
  constructor
  · intro h i v hv
    rw [inStep_iff_mem] at hv ⊢
    exact h i v hv
  · intro h i v hv
    rw [← inStep_iff_mem] at hv ⊢
    exact h i v hv

/-- **Shifting the composition chain.** An invertible matrix maps each lattice of the
composition chain of `C` onto the lattice `d` steps further exactly when it lies in the chain
coset of the jumps of `C`. -/
theorem shifts_compositionChain_iff (d : ℤ) (x : GeneralLinear (m + 1) F) :
    CriticalDerived.Shifts (compositionChain hϖ C) d (Matrix.GeneralLinearGroup.toLin x) ↔
      x ∈ chainCoset hϖ C.length (compositionJumps C) d := by
  unfold CriticalDerived.Shifts
  rw [← map_inv, Matrix.GeneralLinearGroup.coe_toLin, Matrix.GeneralLinearGroup.coe_toLin,
    mem_endFiltration_iff, mem_endFiltration_iff]
  rfl

/-- **The cosets of `ζ^{ν s}`.** If `C` is shift-periodic with translation `s` and block shift
`t`, then `ζ^{-ν s} x ∈ J0 F (blkOf C)` exactly when `x` lies in the chain coset of the jumps of
`C` with shift `ν t`. -/
theorem rotation_inv_mul_mem_J0_iff {s t : ℕ} (hs : s ≤ m + 1) (hper : IsShiftPeriodic C s t)
    (ν : ℤ) (x : GeneralLinear (m + 1) F) :
    (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * x ∈ J0 F (blkOf C) ↔
      x ∈ chainCoset hϖ C.length (compositionJumps C) (ν * t) :=
  (ParahoricRotationCoset.mem_coset_iff_shifts hϖ C hs hper ν x).trans
    (shifts_compositionChain_iff hϖ C _ x)

/-- **The parahoric subgroup.** `J0 F (blkOf C)` is the chain coset of the jumps of `C` with
shift `0`. -/
theorem mem_J0_iff (x : GeneralLinear (m + 1) F) :
    x ∈ J0 F (blkOf C) ↔ x ∈ chainCoset hϖ C.length (compositionJumps C) 0 := by
  rw [← shifts_compositionChain_iff]
  exact ⟨CyclicInductionParahoricSupport.shifts_toLin_of_mem_J0 hϖ C,
    ParahoricRotationCoset.mem_J0_of_shifts_zero hϖ C⟩

end Composition

/-! ### Invariance of the jump counts -/

section Count

variable (T : ℕ) {n : ℕ} (r : Fin n → ℤ)

/-- The number of coordinates `p` with `r_p ≡ i (mod T)`. -/
def jumpCount (i : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin n => (T : ℤ) ∣ i - r p).card

/-- The least `c` with `i ≤ r_p + T c`. -/
private def stepOrd (p : Fin n) (i : ℤ) : ℤ := -((r p - i) / T)

private theorem le_iff_stepOrd_le (hT : 0 < T) (p : Fin n) (i z : ℤ) :
    i ≤ r p + T * z ↔ stepOrd T r p i ≤ z := by
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  rw [stepOrd, neg_le, Int.le_ediv_iff_mul_le hT']
  constructor <;> intro h <;> linarith [mul_comm z (T : ℤ)]

private theorem le_stepOrd (hT : 0 < T) (p : Fin n) (i : ℤ) :
    i ≤ r p + T * stepOrd T r p i :=
  (le_iff_stepOrd_le T r hT p i _).mpr le_rfl

private theorem stepOrd_succ (hT : 0 < T) (p : Fin n) (i : ℤ) :
    stepOrd T r p (i + 1) = stepOrd T r p i + if (T : ℤ) ∣ i - r p then 1 else 0 := by
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  unfold stepOrd
  set A := r p - i with hA
  have hA' : r p - (i + 1) = A - 1 := by omega
  rw [hA']
  have hdvd : (T : ℤ) ∣ i - r p ↔ A % T = 0 := by
    rw [← Int.dvd_iff_emod_eq_zero, hA, ← dvd_neg, neg_sub]
  have hdiv := Int.mul_ediv_add_emod A T
  have hmod0 := Int.emod_nonneg A hT'.ne'
  have hmodT := Int.emod_lt_of_pos A hT'
  by_cases h : A % T = 0
  · rw [ite_eq_left (hdvd.mpr h)]
    have : (A - 1) / T = A / T - 1 :=
      ((Int.ediv_emod_unique (a := A - 1) (r := (T : ℤ) - 1) (q := A / T - 1) hT').mpr
        ⟨by rw [h] at hdiv; linarith, by omega, by omega⟩).1
    rw [this]
    ring
  · rw [ite_eq_right (fun h' => h (hdvd.mp h'))]
    have : (A - 1) / T = A / T :=
      ((Int.ediv_emod_unique (a := A - 1) (r := A % T - 1) (q := A / T) hT').mpr
        ⟨by linarith, by omega, by omega⟩).1
    rw [this]
    ring

private theorem stepOrd_mem_integer (hT : 0 < T) {d : ℤ} {X : Matrix (Fin n) (Fin n) F}
    (hX : MatBound hϖ T r d X) (i : ℤ) (p q : Fin n) :
    (ϖ : F) ^ (-stepOrd T r p (i + d)) * X p q * (ϖ : F) ^ stepOrd T r q i ∈ 𝒪[F] := by
  have hπ₀ : (ϖ : F) ≠ 0 := coe_uniformizer_ne_zero hϖ
  by_cases hXpq : X p q = 0
  · rw [hXpq, mul_zero, zero_mul]
    exact zero_mem _
  have h1 : (ϖ : F) ^ (-stepOrd T r p (i + d)) * X p q ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hπ₀) hXpq
  apply mem_integer_of_ordOf_nonneg hϖ (mul_ne_zero h1 (zpow_ne_zero _ hπ₀))
  rw [ordOf_mul hϖ h1 (zpow_ne_zero _ hπ₀), ordOf_mul hϖ (zpow_ne_zero _ hπ₀) hXpq,
    ordOf_zpow, ordOf_zpow]
  have hle : stepOrd T r p (i + d) ≤ ordOf hϖ (X p q) + stepOrd T r q i := by
    rw [← le_iff_stepOrd_le T r hT, mul_add]
    linarith [hX p q hXpq, le_stepOrd T r hT q i]
  omega

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem valuation_le_one_of_mem {y : F} (hy : y ∈ 𝒪[F]) : valuation F y ≤ 1 :=
  (Valuation.mem_integer_iff _ _).mp hy

/-- The order of the determinant of an element of a chain coset, computed from one lattice. -/
private theorem ordOf_det_eq (hT : 0 < T) {k : ℤ} {x : GeneralLinear n F}
    (hx : x ∈ chainCoset hϖ T r k) (i : ℤ) :
    ordOf hϖ (x : Matrix (Fin n) (Fin n) F).det =
      ∑ p, (stepOrd T r p (i + k) - stepOrd T r p i) := by
  classical
  have hπ₀ : (ϖ : F) ≠ 0 := coe_uniformizer_ne_zero hϖ
  set Dm : Matrix (Fin n) (Fin n) F := diagonal fun p => (ϖ : F) ^ (-stepOrd T r p (i + k))
  set Dp : Matrix (Fin n) (Fin n) F := diagonal fun p => (ϖ : F) ^ stepOrd T r p (i + k)
  set Em : Matrix (Fin n) (Fin n) F := diagonal fun p => (ϖ : F) ^ (-stepOrd T r p i)
  set Ep : Matrix (Fin n) (Fin n) F := diagonal fun p => (ϖ : F) ^ stepOrd T r p i
  set X : Matrix (Fin n) (Fin n) F := (x : Matrix (Fin n) (Fin n) F)
  set X' : Matrix (Fin n) (Fin n) F := ((x⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
  set Y := Dm * X * Ep
  set Y' := Em * X' * Dp
  have hY : ∀ p q, Y p q ∈ 𝒪[F] := by
    intro p q
    simp only [Y, Dm, Ep, mul_diagonal, diagonal_mul]
    exact stepOrd_mem_integer hϖ T r hT hx.1 i p q
  have hY' : ∀ p q, Y' p q ∈ 𝒪[F] := by
    intro p q
    have h := stepOrd_mem_integer hϖ T r hT hx.2 (i + k) p q
    rw [show i + k + -k = i by ring] at h
    simp only [Y', Em, Dp, mul_diagonal, diagonal_mul]
    exact h
  have hEE : Ep * Em = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext p
    rw [← zpow_add₀ hπ₀, add_neg_cancel, zpow_zero]
  have hDD : Dm * Dp = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext p
    rw [← zpow_add₀ hπ₀, neg_add_cancel, zpow_zero]
  have hXX : X * X' = 1 := by
    simp only [X, X']
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hYY : Y * Y' = 1 := by
    calc Y * Y' = Dm * X * (Ep * Em) * X' * Dp := by simp only [Y, Y', Matrix.mul_assoc]
      _ = Dm * (X * X') * Dp := by rw [hEE, Matrix.mul_one, Matrix.mul_assoc Dm X X']
      _ = 1 := by rw [hXX, Matrix.mul_one, hDD]
  have hdetY := ParabolicConjugateParahoric.det_mem_integer (fun p q => valuation_le_one_of_mem (hY p q))
  have hdetY' := ParabolicConjugateParahoric.det_mem_integer (fun p q => valuation_le_one_of_mem (hY' p q))
  have hdet1 : Y.det * Y'.det = 1 := by rw [← det_mul, hYY, det_one]
  have hYne : Y.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet1
  have hY'ne : Y'.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet1
  have hord : ordOf hϖ Y.det = 0 := by
    have h1 := ordOf_nonneg hϖ hYne hdetY
    have h2 := ordOf_nonneg hϖ hY'ne hdetY'
    have h3 : ordOf hϖ Y.det + ordOf hϖ Y'.det = 0 := by
      rw [← ordOf_mul hϖ hYne hY'ne, hdet1]
      simpa using ordOf_zpow hϖ 0
    omega
  have hXne : X.det ≠ 0 := by
    intro h
    have := congrArg det hXX
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have hprod : ∀ e : Fin n → ℤ, ordOf hϖ (∏ p, (ϖ : F) ^ e p) = ∑ p, e p := by
    intro e
    rw [ordOf_prod hϖ _ _ (fun p _ => zpow_ne_zero _ hπ₀)]
    simp only [ordOf_zpow]
  have hDmne : Dm.det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => zpow_ne_zero _ hπ₀
  have hEpne : Ep.det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => zpow_ne_zero _ hπ₀
  have hsplit : ordOf hϖ Y.det = ordOf hϖ Dm.det + ordOf hϖ X.det + ordOf hϖ Ep.det := by
    simp only [Y, det_mul]
    rw [ordOf_mul hϖ (mul_ne_zero hDmne hXne) hEpne, ordOf_mul hϖ hDmne hXne]
  have hDm : ordOf hϖ Dm.det = ∑ p, -stepOrd T r p (i + k) := by
    rw [det_diagonal, hprod]
  have hEp : ordOf hϖ Ep.det = ∑ p, stepOrd T r p i := by
    rw [det_diagonal, hprod]
  rw [hsplit, hDm, hEp] at hord
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_neg_distrib] at hord
  linarith

/-- **Invariance of the jump counts.** If some invertible matrix maps each coordinate lattice
`Λ_i` onto `Λ_{i+k}`, then for every `i` there are as many coordinates with `r_p ≡ i + k` as
with `r_p ≡ i` modulo `T`. -/
theorem jumpCount_add_eq (hT : 0 < T) {k : ℤ} {x : GeneralLinear n F}
    (hx : x ∈ chainCoset hϖ T r k) (i : ℤ) :
    jumpCount T r (i + k) = jumpCount T r i := by
  classical
  have h0 := ordOf_det_eq hϖ T r hT hx i
  have h1 := ordOf_det_eq hϖ T r hT hx (i + 1)
  rw [h0, show i + 1 + k = (i + k) + 1 by ring] at h1
  simp only [stepOrd_succ T r hT] at h1
  have hsum : ∀ j : ℤ, (∑ p : Fin n, (if (T : ℤ) ∣ j - r p then (1 : ℤ) else 0)) =
      (jumpCount T r j : ℤ) := by
    intro j
    rw [Finset.sum_boole]
    rfl
  have h2 : ∑ p : Fin n, ((stepOrd T r p (i + k) + if (T : ℤ) ∣ i + k - r p then 1 else 0) -
      (stepOrd T r p i + if (T : ℤ) ∣ i - r p then 1 else 0)) =
      ∑ p : Fin n, (stepOrd T r p (i + k) - stepOrd T r p i) +
        ((∑ p : Fin n, if (T : ℤ) ∣ i + k - r p then (1 : ℤ) else 0) -
          ∑ p : Fin n, if (T : ℤ) ∣ i - r p then (1 : ℤ) else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    funext p
    ring
  rw [h2, hsum, hsum] at h1
  exact_mod_cast (by linarith : (jumpCount T r (i + k) : ℤ) = jumpCount T r i)

end Count

end DiagonalChainCoset

universe u

open DiagonalChainCoset in
/-- **Coordinate chain cosets.** Let `F` be a nonarchimedean local field with uniformizer `ϖ`.
For a period `T`, jumps `r : Fin n → ℤ` and a shift `k`:

* a matrix maps every coordinate lattice `Λ_i` into `Λ_{i+d}` exactly when its entries satisfy
  the bounds `MatBound`;
* the chain coset of `(r, k)` contains the block-diagonal part of each of its parabolic
  elements, for every block shape;
* a block-diagonal matrix lies in it exactly when each block lies in the chain coset of the
  restriction of `r` to that block;
* conjugation by the permutation matrix of `σ` carries the chain coset of `r ∘ σ` onto that of
  `r`;
* if `T > 0` and the chain coset is nonempty, the number of coordinates with `r_p ≡ i (mod T)`
  equals the number with `r_p ≡ i + k (mod T)`, for every `i`.

For a block shape `C` of `m + 1`, the parahoric subgroup `J0 F (blkOf C)` is the chain coset of
the jumps of the composition chain of `C` with shift `0`; and if `C` is shift-periodic with
translation `s ≤ m + 1` and block shift `t`, then `ζ^{-ν s} x ∈ J0 F (blkOf C)` exactly when `x`
lies in that chain coset with shift `ν t`, where `ζ = iwahoriRotation hϖ m`. -/
def DiagonalChainCosetStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ),
    (∀ (T : ℕ) {n : ℕ} (r : Fin n → ℤ) (k : ℤ),
      (∀ (d : ℤ) (X : Matrix (Fin n) (Fin n) F),
        (∀ i v, InStep hϖ T r i v → InStep hϖ T r (i + d) (X *ᵥ v)) ↔ MatBound hϖ T r d X) ∧
      (∀ B : BlockShape n, BlockDiagonalCoset.BlockDiagonalClosed B (chainCoset hϖ T r k)) ∧
      (∀ (B : BlockShape n) (ℓ : B.Levi F),
        B.leviEmbedding F ℓ ∈ chainCoset hϖ T r k ↔
          ∀ i, ℓ i ∈ chainCoset hϖ T (fun a => r (B.index i a)) k) ∧
      (∀ (σ : Equiv.Perm (Fin n)) (x : GeneralLinear n F),
        permutation n F σ * x * (permutation n F σ)⁻¹ ∈ chainCoset hϖ T r k ↔
          x ∈ chainCoset hϖ T (r ∘ σ) k) ∧
      (0 < T → ∀ x ∈ chainCoset hϖ T r k, ∀ i : ℤ, jumpCount T r (i + k) = jumpCount T r i)) ∧
    ∀ {m : ℕ} (C : BlockShape (m + 1)),
      (∀ x : GeneralLinear (m + 1) F,
        x ∈ J0 F (blkOf C) ↔ x ∈ chainCoset hϖ C.length (compositionJumps C) 0) ∧
      ∀ {s t : ℕ}, s ≤ m + 1 → IsShiftPeriodic C s t → ∀ (ν : ℤ) (x : GeneralLinear (m + 1) F),
        (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * x ∈ J0 F (blkOf C) ↔
          x ∈ chainCoset hϖ C.length (compositionJumps C) (ν * t)

theorem diagonalChainCoset : DiagonalChainCosetStatement.{u} := by
  intro F _ _ _ _ ϖ hϖ
  refine ⟨fun T n r k => ⟨fun d X => DiagonalChainCoset.mapsStep_iff hϖ T r d X,
    fun B => DiagonalChainCoset.blockDiagonalClosed_chainCoset hϖ T r k B,
    fun B ℓ => DiagonalChainCoset.leviEmbedding_mem_chainCoset_iff hϖ T r k B ℓ,
    fun σ x => DiagonalChainCoset.permutation_conj_mem_chainCoset_iff hϖ T r k σ x,
    fun hT _ hx i => DiagonalChainCoset.jumpCount_add_eq hϖ T r hT hx i⟩,
    fun C => ⟨fun x => DiagonalChainCoset.mem_J0_iff hϖ C x,
      fun hs hper ν x => DiagonalChainCoset.rotation_inv_mul_mem_J0_iff hϖ C hs hper ν x⟩⟩

end Langlands.BaseChange
