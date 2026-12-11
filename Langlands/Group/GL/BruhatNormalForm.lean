import Langlands.Group.GL.UpperBruhatCoordinatesProof
import Langlands.Group.GL.UpperBruhatFiltrationGeometryProof
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Monomial matrices and the Bruhat normal form

Over a field `K`, every `g ∈ GL_n(K)` has a unique factorization `g = u * m * v` with `u`
and `v` upper unipotent, `m` monomial and `m * v * m⁻¹` lower unipotent.
-/

noncomputable section

namespace Langlands.GeneralLinear

namespace BruhatNormalForm

universe u

open UpperBruhatCoordinates

variable {K : Type u} [Field K] {n : ℕ}

/-- A monomial matrix: a diagonal matrix times a permutation matrix. -/
def IsMonomial (m : GeneralLinear n K) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ), m = Iwasawa.diagonalUnits d * permutation n K σ

/-- Conjugation by a diagonal matrix, entrywise. -/
theorem diagonalUnits_conj_apply (d : Fin n → Kˣ) (g : GeneralLinear n K) (i j : Fin n) :
    (Iwasawa.diagonalUnits d * g * (Iwasawa.diagonalUnits d)⁻¹) i j =
      (d i : K) * g i j * (((d j)⁻¹ : Kˣ) : K) := by
  rw [← map_inv, Iwasawa.diagonalUnits_mul_mul_apply]
  rfl

theorem diagonalUnits_conj_mem_lowerUnipotent (d : Fin n → Kˣ) {g : GeneralLinear n K}
    (hg : g ∈ lowerUnipotent n K) :
    Iwasawa.diagonalUnits d * g * (Iwasawa.diagonalUnits d)⁻¹ ∈ lowerUnipotent n K := by
  rw [mem_lowerUnipotent_iff] at hg ⊢
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [diagonalUnits_conj_apply, hg.1 i j hij, mul_zero, zero_mul]
  · rw [diagonalUnits_conj_apply, hg.2 i, mul_one, Units.mul_inv]

theorem diagonalUnits_conj_mem_upperUnipotent (d : Fin n → Kˣ) {g : GeneralLinear n K}
    (hg : g ∈ upperUnipotent n K) :
    Iwasawa.diagonalUnits d * g * (Iwasawa.diagonalUnits d)⁻¹ ∈ upperUnipotent n K := by
  rw [mem_upperUnipotent_iff] at hg ⊢
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [diagonalUnits_conj_apply, hg.1 i j hij, mul_zero, zero_mul]
  · rw [diagonalUnits_conj_apply, hg.2 i, mul_one, Units.mul_inv]

theorem diagonalUnits_eq_one_of_mem_upperUnipotent {d : Fin n → Kˣ}
    (hd : Iwasawa.diagonalUnits d ∈ upperUnipotent n K) : Iwasawa.diagonalUnits d = 1 := by
  have h1 : d = 1 := by
    funext i
    apply Units.ext
    have := hd.2 i
    change (Matrix.diagonal fun i => (d i : K)) i i = 1 at this
    simpa using this
  rw [h1, map_one]

/-- The upper triangular matrix `b` divided by its diagonal is upper unipotent. -/
private theorem mul_inv_diag_mem_upperUnipotent {b : GeneralLinear n K}
    (hb : b ∈ upperTriangularSubgroup n K) (hd : ∀ i, b i i ≠ 0) :
    b * (Iwasawa.diagonalUnits fun i => Units.mk0 (b i i) (hd i))⁻¹ ∈ upperUnipotent n K := by
  rw [mem_upperTriangularSubgroup_iff] at hb
  rw [← map_inv, mem_upperUnipotent_iff]
  have he (i j : Fin n) : (b * Iwasawa.diagonalUnits (fun i => Units.mk0 (b i i) (hd i))⁻¹) i j =
      b i j * (b j j)⁻¹ := by
    show ((b.val * (Iwasawa.diagonalUnits (fun i => Units.mk0 (b i i) (hd i))⁻¹).val :
      Matrix (Fin n) (Fin n) K)) i j = _
    rw [Iwasawa.diagonalUnits_val, Matrix.mul_diagonal]
    simp
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [he, hb i j hij, zero_mul]
  · rw [he, mul_inv_cancel₀ (hd i)]

/-- **Existence of the Bruhat normal form.** -/
theorem exists_normalForm (g : GeneralLinear n K) :
    ∃ u ∈ upperUnipotent n K, ∃ m, IsMonomial m ∧ ∃ v ∈ upperUnipotent n K,
      m * v * m⁻¹ ∈ lowerUnipotent n K ∧ g = u * m * v := by
  obtain ⟨σ, hσ⟩ := exists_mem_upperBruhatCell g
  obtain ⟨⟨b, v⟩, hx⟩ := upperBruhatCellMap_surjective σ ⟨g, hσ⟩
  have hg : g = b.val * permutation n K σ * v.val := (congrArg Subtype.val hx).symm
  have hd (i : Fin n) : b.val i i ≠ 0 :=
    diag_ne_zero_of_upper b.val b.property i
  let D := Iwasawa.diagonalUnits fun i => Units.mk0 (b.val i i) (hd i)
  refine ⟨b.val * D⁻¹, mul_inv_diag_mem_upperUnipotent b.property hd,
    D * permutation n K σ, ⟨σ, _, rfl⟩, v.val, v.property.1, ?_, ?_⟩
  · have hv : permutation n K σ * v.val * (permutation n K σ)⁻¹ ∈ lowerUnipotent n K :=
      ((mem_permutationUnipotentMinus_iff n K σ v.val).mp v.property).2
    have := diagonalUnits_conj_mem_lowerUnipotent
      (fun i => Units.mk0 (b.val i i) (hd i)) hv
    convert this using 1
    simp only [D]
    group
  · rw [hg]
    simp only [D]
    group

/-- **Uniqueness of the Bruhat normal form.** -/
theorem normalForm_unique {u m v u' m' v' : GeneralLinear n K}
    (hu : u ∈ upperUnipotent n K) (hm : IsMonomial m) (hv : v ∈ upperUnipotent n K)
    (hc : m * v * m⁻¹ ∈ lowerUnipotent n K)
    (hu' : u' ∈ upperUnipotent n K) (hm' : IsMonomial m') (hv' : v' ∈ upperUnipotent n K)
    (hc' : m' * v' * m'⁻¹ ∈ lowerUnipotent n K)
    (h : u * m * v = u' * m' * v') : u = u' ∧ m = m' ∧ v = v' := by
  obtain ⟨σ, d, rfl⟩ := hm
  obtain ⟨σ', d', rfl⟩ := hm'
  have hminus (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) {v : GeneralLinear n K}
      (hv : v ∈ upperUnipotent n K)
      (hc : Iwasawa.diagonalUnits d * permutation n K σ * v *
        (Iwasawa.diagonalUnits d * permutation n K σ)⁻¹ ∈ lowerUnipotent n K) :
      v ∈ permutationUnipotentMinus n K σ := by
    refine (mem_permutationUnipotentMinus_iff n K σ v).mpr ⟨hv, ?_⟩
    have := diagonalUnits_conj_mem_lowerUnipotent d⁻¹ hc
    convert this using 1
    simp only [map_inv]
    group
  have hb (d : Fin n → Kˣ) {u : GeneralLinear n K} (hu : u ∈ upperUnipotent n K) :
      u * Iwasawa.diagonalUnits d ∈ upperTriangularSubgroup n K :=
    mul_mem (upperUnipotent_le_upperTriangular n K hu) (diagonalUnits_mem_upperTriangular n d)
  let x : upperTriangularSubgroup n K × permutationUnipotentMinus n K σ :=
    (⟨u * Iwasawa.diagonalUnits d, hb d hu⟩, ⟨v, hminus σ d hv hc⟩)
  have hx : (upperBruhatCellMap n K σ x).val = u * (Iwasawa.diagonalUnits d * permutation n K σ) * v := by
    simp only [upperBruhatCellMap_val, x]
    group
  have hσσ' : σ = σ' := by
    let x' : upperTriangularSubgroup n K × permutationUnipotentMinus n K σ' :=
      (⟨u' * Iwasawa.diagonalUnits d', hb d' hu'⟩, ⟨v', hminus σ' d' hv' hc'⟩)
    have hx' : (upperBruhatCellMap n K σ' x').val =
        u' * (Iwasawa.diagonalUnits d' * permutation n K σ') * v' := by
      simp only [upperBruhatCellMap_val, x']
      group
    have hm1 : u * (Iwasawa.diagonalUnits d * permutation n K σ) * v ∈ upperBruhatCell n K σ :=
      hx ▸ (upperBruhatCellMap n K σ x).property
    have hm2 : u * (Iwasawa.diagonalUnits d * permutation n K σ) * v ∈
        upperBruhatCell n K σ' := by
      rw [h, ← hx']
      exact (upperBruhatCellMap n K σ' x').property
    exact upperBruhatCell_index_eq hm1 hm2
  subst hσσ'
  let x' : upperTriangularSubgroup n K × permutationUnipotentMinus n K σ :=
    (⟨u' * Iwasawa.diagonalUnits d', hb d' hu'⟩, ⟨v', hminus σ d' hv' hc'⟩)
  have hx' : (upperBruhatCellMap n K σ x').val =
      u' * (Iwasawa.diagonalUnits d' * permutation n K σ) * v' := by
    simp only [upperBruhatCellMap_val, x']
    group
  have hxx : x = x' := upperBruhatCellMap_injective σ (Subtype.ext (by rw [hx, hx', h]))
  have h1 : u * Iwasawa.diagonalUnits d = u' * Iwasawa.diagonalUnits d' :=
    congrArg Subtype.val (congrArg Prod.fst hxx)
  have h2 : v = v' := congrArg Subtype.val (congrArg Prod.snd hxx)
  have hD : Iwasawa.diagonalUnits (d' * d⁻¹) = 1 := by
    apply diagonalUnits_eq_one_of_mem_upperUnipotent
    have : Iwasawa.diagonalUnits (d' * d⁻¹) = u'⁻¹ * u := by
      rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h1, mul_inv_cancel_right]
    rw [this]
    exact mul_mem (inv_mem hu') hu
  have hdd : Iwasawa.diagonalUnits d' = Iwasawa.diagonalUnits d := by
    rw [map_mul, map_inv, mul_inv_eq_one] at hD
    exact hD
  rw [hdd] at h1
  exact ⟨mul_right_cancel h1, by rw [hdd], h2⟩


/-- Entries of a monomial matrix. -/
theorem monomial_apply (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) (i j : Fin n) :
    (Iwasawa.diagonalUnits d * permutation n K σ) i j = if σ j = i then (d i : K) else 0 := by
  show ((Iwasawa.diagonalUnits d).val * (permutation n K σ).val) i j = _
  rw [Iwasawa.diagonalUnits_val, Matrix.diagonal_mul]
  have := permutation_entry n K σ i j
  change (permutation n K σ).val i j = _ at this
  rw [this]
  split_ifs <;> simp

/-- Monomial matrices are those with exactly one nonzero entry in each row, placed along a
permutation. -/
theorem isMonomial_iff_support (m : GeneralLinear n K) :
    IsMonomial m ↔ ∃ τ : Equiv.Perm (Fin n), ∀ i j, m i j ≠ 0 ↔ j = τ i := by
  constructor
  · rintro ⟨σ, d, rfl⟩
    refine ⟨σ⁻¹, fun i j => ?_⟩
    rw [monomial_apply]
    split_ifs with h
    · simp only [ne_eq, Units.ne_zero, not_false_eq_true, true_iff]
      rw [← h]
      simp
    · simp only [ne_eq, not_true_eq_false, false_iff]
      intro hj
      apply h
      rw [hj]
      simp
  · rintro ⟨τ, hτ⟩
    have hd (i : Fin n) : m i (τ i) ≠ 0 := (hτ i (τ i)).mpr rfl
    refine ⟨τ⁻¹, fun i => Units.mk0 _ (hd i), ?_⟩
    apply Units.ext
    ext i j
    have := monomial_apply (K := K) τ⁻¹ (fun i => Units.mk0 _ (hd i)) i j
    rw [this]
    by_cases h : j = τ i
    · subst h
      simp
    · have h' : τ⁻¹ j ≠ i := by
        intro he
        apply h
        rw [← he]
        simp
      rw [ite_eq_right_iff.mpr (fun h => absurd h h')]
      by_contra hne
      exact h ((hτ i j).mp hne)

theorem isMonomial_inv {m : GeneralLinear n K} (hm : IsMonomial m) : IsMonomial m⁻¹ := by
  obtain ⟨σ, d, rfl⟩ := hm
  refine ⟨σ⁻¹, fun i => (d (σ i))⁻¹, ?_⟩
  rw [mul_inv_rev, permutation_inv, ← map_inv, permutation_mul_diagonalUnits]
  congr 2

theorem isMonomial_mul {m m' : GeneralLinear n K} (hm : IsMonomial m) (hm' : IsMonomial m') :
    IsMonomial (m * m') := by
  obtain ⟨σ, d, rfl⟩ := hm
  obtain ⟨σ', d', rfl⟩ := hm'
  refine ⟨σ * σ', d * fun i => d' (σ⁻¹ i), ?_⟩
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (permutation n K σ),
    permutation_mul_diagonalUnits]
  simp only [mul_assoc]

theorem isMonomial_diagonalUnits (d : Fin n → Kˣ) : IsMonomial (Iwasawa.diagonalUnits d) :=
  ⟨1, d, by rw [map_one, mul_one]⟩

/-- An invertible matrix conjugating a diagonal matrix with distinct entries to a diagonal
matrix is monomial. -/
theorem isMonomial_of_conj_diag {g b : GeneralLinear n K} (a : Fin n → Kˣ)
    (ha : Function.Injective fun i => (a i : K)) (hb : Matrix.IsDiag b.val)
    (hcomm : b * g = g * Iwasawa.diagonalUnits a) : IsMonomial g := by
  have hentry (i j : Fin n) : b i i * g i j = g i j * (a j : K) := by
    have h := congrArg (fun x : GeneralLinear n K => x.val i j) hcomm
    simp only [Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.mul_diagonal] at h
    rw [← hb.diagonal_diag, Matrix.diagonal_mul] at h
    exact h
  have hrow (i : Fin n) : ∃ j, g i j ≠ 0 := by
    by_contra h
    push Not at h
    have := congrArg (fun x : GeneralLinear n K => x.val i i) (mul_inv_cancel g)
    simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, Matrix.one_apply_eq] at this
    simp [h] at this
  have huniq (i j j' : Fin n) (hj : g i j ≠ 0) (hj' : g i j' ≠ 0) : j = j' := by
    apply ha
    have e1 : b i i = (a j : K) := mul_right_cancel₀ hj ((hentry i j).trans (mul_comm _ _))
    have e2 : b i i = (a j' : K) := mul_right_cancel₀ hj' ((hentry i j').trans (mul_comm _ _))
    exact e1.symm.trans e2
  choose τ hτ using hrow
  have hτ_iff (i j : Fin n) : g i j ≠ 0 ↔ j = τ i :=
    ⟨fun h => huniq i j (τ i) h (hτ i), fun h => h ▸ hτ i⟩
  have hsurj : Function.Surjective τ := by
    intro j
    by_contra h
    push Not at h
    have hcol (i : Fin n) : g i j = 0 := by
      by_contra hne
      exact h i ((hτ_iff i j).mp hne).symm
    have := congrArg (fun x : GeneralLinear n K => x.val j j) (inv_mul_cancel g)
    simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, Matrix.one_apply_eq] at this
    simp [hcol] at this
  have hinj : Function.Injective τ := Finite.injective_iff_surjective.mpr hsurj
  exact (isMonomial_iff_support g).mpr ⟨Equiv.ofBijective τ ⟨hinj, hsurj⟩, hτ_iff⟩

/-- Conjugating an upper unipotent matrix by a monomial matrix into the upper triangular
matrices gives an upper unipotent matrix. -/
theorem monomial_conj_mem_upperUnipotent {x h : GeneralLinear n K} (hx : IsMonomial x)
    (hh : h ∈ upperUnipotent n K) (hb : x * h * x⁻¹ ∈ upperTriangularSubgroup n K) :
    x * h * x⁻¹ ∈ upperUnipotent n K := by
  refine ⟨hb, fun i => ?_⟩
  obtain ⟨σ, d, rfl⟩ := hx
  have : Iwasawa.diagonalUnits d * permutation n K σ * h *
      (Iwasawa.diagonalUnits d * permutation n K σ)⁻¹ =
      Iwasawa.diagonalUnits d * (permutation n K σ * h * (permutation n K σ)⁻¹) *
        (Iwasawa.diagonalUnits d)⁻¹ := by group
  rw [this, diagonalUnits_conj_apply, permutation_conjugate_entry, hh.2, mul_one, Units.mul_inv]

/-- Two monomial matrices in the same double coset of the upper triangular group differ by a
diagonal matrix. -/
theorem monomial_eq_diag_mul_of_mem_doubleCoset {m m' b b' : GeneralLinear n K}
    (hm : IsMonomial m) (hm' : IsMonomial m') (hb : b ∈ upperTriangularSubgroup n K)
    (hb' : b' ∈ upperTriangularSubgroup n K) (h : m' = b * m * b') :
    ∃ d : Fin n → Kˣ, m' = Iwasawa.diagonalUnits d * m := by
  obtain ⟨σ, d, rfl⟩ := hm
  obtain ⟨σ', d', rfl⟩ := hm'
  have h1 : Iwasawa.diagonalUnits d' * permutation n K σ' ∈ upperBruhatCell n K σ :=
    ⟨b * Iwasawa.diagonalUnits d, mul_mem hb (diagonalUnits_mem_upperTriangular n d), b', hb',
      by rw [h]; group⟩
  have h2 : Iwasawa.diagonalUnits d' * permutation n K σ' ∈ upperBruhatCell n K σ' :=
    ⟨Iwasawa.diagonalUnits d', diagonalUnits_mem_upperTriangular n d', 1, one_mem _,
      by rw [mul_one]⟩
  obtain rfl := upperBruhatCell_index_eq h1 h2
  exact ⟨d' * d⁻¹, by rw [map_mul, map_inv]; group⟩

/-- Diagonal matrices in the units. -/
theorem isDiag_diagonalUnits (d : Fin n → Kˣ) : Matrix.IsDiag (Iwasawa.diagonalUnits d).val := by
  rw [Iwasawa.diagonalUnits_val]
  exact Matrix.isDiag_diagonal _

theorem exists_diagonalUnits_of_isDiag {g : GeneralLinear n K} (hg : Matrix.IsDiag g.val) :
    ∃ d : Fin n → Kˣ, g = Iwasawa.diagonalUnits d := by
  have hm : IsMonomial g := by
    rw [isMonomial_iff_support]
    refine ⟨1, ?_⟩
    intro i j
    constructor
    · intro h
      by_contra hij
      exact h (hg (Ne.symm (by simpa using hij)))
    · intro h
      rw [h, Equiv.Perm.coe_one, id_eq]
      intro h0
      have := congrArg (fun x : GeneralLinear n K => x.val i i) (mul_inv_cancel g)
      simp only [Units.val_mul, Units.val_one, Matrix.one_apply_eq] at this
      rw [← hg.diagonal_diag, Matrix.diagonal_mul] at this
      simp only [Matrix.diag_apply] at h0 this
      simp [h0] at this
  obtain ⟨σ, d, hgd⟩ := hm
  by_cases hσ : σ = 1
  · subst hσ
    exact ⟨d, by rw [hgd, map_one, mul_one]⟩
  · exfalso
    obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext h)
    have h1 := monomial_apply (K := K) σ d (σ j) j
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ← hgd] at h1
    exact Units.ne_zero (d (σ j)) (h1.symm.trans (hg hj))

/-- Conjugating a diagonal matrix by a monomial matrix gives a diagonal matrix. -/
theorem isDiag_monomial_conj {m b : GeneralLinear n K} (hm : IsMonomial m)
    (hb : Matrix.IsDiag b.val) : Matrix.IsDiag (m * b * m⁻¹).val := by
  obtain ⟨σ, d, rfl⟩ := hm
  have e : Iwasawa.diagonalUnits d * permutation n K σ * b *
      (Iwasawa.diagonalUnits d * permutation n K σ)⁻¹ =
      Iwasawa.diagonalUnits d * (permutation n K σ * b * (permutation n K σ)⁻¹) *
        (Iwasawa.diagonalUnits d)⁻¹ := by group
  intro i j hij
  have hb' : b (σ⁻¹ i) (σ⁻¹ j) = 0 := hb fun h => hij (σ⁻¹.injective h)
  change (Iwasawa.diagonalUnits d * permutation n K σ * b *
    (Iwasawa.diagonalUnits d * permutation n K σ)⁻¹) i j = 0
  rw [e, diagonalUnits_conj_apply, permutation_conjugate_entry, hb', mul_zero, zero_mul]

/-- A matrix commuting with a diagonal matrix with distinct diagonal entries is diagonal. -/
theorem isDiag_of_comm_diagonalUnits {g : GeneralLinear n K} (a : Fin n → Kˣ)
    (ha : Function.Injective fun i => (a i : K))
    (hcomm : Iwasawa.diagonalUnits a * g = g * Iwasawa.diagonalUnits a) :
    Matrix.IsDiag g.val := by
  intro i j hij
  have h := congrArg (fun x : GeneralLinear n K => x.val i j) hcomm
  simp only [Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at h
  by_contra hne
  exact hij (ha (mul_right_cancel₀ hne (h.trans (mul_comm _ _))))

/-- A matrix commuting with a diagonal matrix vanishes at the entries where the diagonal
entries differ. -/
theorem eq_zero_of_comm_diagonalUnits {g : GeneralLinear n K} (a : Fin n → Kˣ)
    (hcomm : Iwasawa.diagonalUnits a * g = g * Iwasawa.diagonalUnits a) {i j : Fin n}
    (hij : (a i : K) ≠ a j) : g i j = 0 := by
  have h := congrArg (fun x : GeneralLinear n K => x.val i j) hcomm
  simp only [Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at h
  by_contra hne
  exact hij (mul_right_cancel₀ hne (h.trans (mul_comm _ _)))

/-- A matrix vanishing at the entries where the diagonal entries of a diagonal matrix differ
commutes with it. -/
theorem comm_diagonalUnits_of_eq_zero {g : GeneralLinear n K} (a : Fin n → Kˣ)
    (h : ∀ i j, (a i : K) ≠ a j → g i j = 0) :
    Iwasawa.diagonalUnits a * g = g * Iwasawa.diagonalUnits a := by
  apply Units.ext
  ext i j
  simp only [Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  by_cases hij : (a i : K) = a j
  · rw [hij, mul_comm]
  · have := h i j hij
    change g.val i j = 0 at this
    rw [this, mul_zero, zero_mul]

/-- Two monomial matrices with the same permutation differ by a diagonal matrix. -/
theorem monomial_mul_inv_of_perm_eq (σ : Equiv.Perm (Fin n)) (d d' : Fin n → Kˣ) :
    Iwasawa.diagonalUnits d * permutation n K σ *
        (Iwasawa.diagonalUnits d' * permutation n K σ)⁻¹ =
      Iwasawa.diagonalUnits (d * d'⁻¹) := by
  rw [map_mul, map_inv]
  group

section Product

variable {W : Type*} {L : W → Type*} [∀ w, Field (L w)]

/-- Componentwise monomial elements of a product of general linear groups. -/
def IsPiMonomial (m : ∀ w, GeneralLinear n (L w)) : Prop := ∀ w, IsMonomial (m w)

/-- Componentwise upper unipotent elements. -/
abbrev piUpper (n : ℕ) (L : W → Type*) [∀ w, Field (L w)] :
    Subgroup (∀ w, GeneralLinear n (L w)) :=
  Subgroup.pi Set.univ fun w => upperUnipotent n (L w)

/-- Componentwise lower unipotent elements. -/
abbrev piLower (n : ℕ) (L : W → Type*) [∀ w, Field (L w)] :
    Subgroup (∀ w, GeneralLinear n (L w)) :=
  Subgroup.pi Set.univ fun w => lowerUnipotent n (L w)

/-- Componentwise upper triangular elements. -/
abbrev piTriangular (n : ℕ) (L : W → Type*) [∀ w, Field (L w)] :
    Subgroup (∀ w, GeneralLinear n (L w)) :=
  Subgroup.pi Set.univ fun w => upperTriangularSubgroup n (L w)

theorem pi_exists_normalForm (g : ∀ w, GeneralLinear n (L w)) :
    ∃ u ∈ piUpper n L, ∃ m, IsPiMonomial m ∧ ∃ v ∈ piUpper n L,
      m * v * m⁻¹ ∈ piLower n L ∧ g = u * m * v := by
  choose u hu m hm v hv hc hg using fun w => exists_normalForm (g w)
  exact ⟨u, fun w _ => hu w, m, hm, v, fun w _ => hv w, fun w _ => hc w, funext hg⟩

theorem pi_normalForm_unique {u m v u' m' v' : ∀ w, GeneralLinear n (L w)}
    (hu : u ∈ piUpper n L) (hm : IsPiMonomial m) (hv : v ∈ piUpper n L)
    (hc : m * v * m⁻¹ ∈ piLower n L)
    (hu' : u' ∈ piUpper n L) (hm' : IsPiMonomial m') (hv' : v' ∈ piUpper n L)
    (hc' : m' * v' * m'⁻¹ ∈ piLower n L)
    (h : u * m * v = u' * m' * v') : u = u' ∧ m = m' ∧ v = v' := by
  have e := fun w => normalForm_unique (hu w trivial) (hm w) (hv w trivial) (hc w trivial)
    (hu' w trivial) (hm' w) (hv' w trivial) (hc' w trivial) (congrFun h w)
  exact ⟨funext fun w => (e w).1, funext fun w => (e w).2.1, funext fun w => (e w).2.2⟩

theorem isPiMonomial_inv {m : ∀ w, GeneralLinear n (L w)} (hm : IsPiMonomial m) :
    IsPiMonomial m⁻¹ := fun w => isMonomial_inv (hm w)

theorem isPiMonomial_mul {m m' : ∀ w, GeneralLinear n (L w)} (hm : IsPiMonomial m)
    (hm' : IsPiMonomial m') : IsPiMonomial (m * m') := fun w => isMonomial_mul (hm w) (hm' w)

end Product

end BruhatNormalForm

namespace NormalFormFixed

variable {H : Type*} [Group H]

/-- If an automorphism `θ` preserves the three factors of a unique normal form `g = u m v`,
and multiplies `g` by a central element `z` that preserves the middle factors, then it fixes
the outer factors and multiplies the middle one by `z`. -/
theorem fixed_of_normalForm {U L : Subgroup H} {Mon : Set H}
    (huniq : ∀ {u m v u' m' v' : H}, u ∈ U → m ∈ Mon → v ∈ U → m * v * m⁻¹ ∈ L →
      u' ∈ U → m' ∈ Mon → v' ∈ U → m' * v' * m'⁻¹ ∈ L → u * m * v = u' * m' * v' →
      u = u' ∧ m = m' ∧ v = v')
    (θ : H ≃* H) (hθU : ∀ x ∈ U, θ x ∈ U) (hθL : ∀ x ∈ L, θ x ∈ L)
    (hθM : ∀ x ∈ Mon, θ x ∈ Mon) {z : H} (hz : ∀ x, z * x = x * z)
    (hzM : ∀ x ∈ Mon, z * x ∈ Mon) {u m v : H} (hu : u ∈ U) (hm : m ∈ Mon) (hv : v ∈ U)
    (hc : m * v * m⁻¹ ∈ L) (hθg : θ (u * m * v) = z * (u * m * v)) :
    θ u = u ∧ θ m = z * m ∧ θ v = v := by
  have hc' : θ m * θ v * (θ m)⁻¹ ∈ L := by
    rw [← map_inv, ← map_mul, ← map_mul]
    exact hθL _ hc
  have hzc : z * m * v * (z * m)⁻¹ ∈ L := by
    rw [show z * m * v * (z * m)⁻¹ = z * (m * v * m⁻¹) * z⁻¹ by group, hz,
      mul_inv_cancel_right]
    exact hc
  have heq : θ u * θ m * θ v = u * (z * m) * v := by
    have hzu : z * (u * m) = u * (z * m) := by rw [← mul_assoc, hz u, mul_assoc]
    rw [← map_mul, ← map_mul, hθg, ← mul_assoc, hzu]
  obtain ⟨h1, h2, h3⟩ := huniq (hθU u hu) (hθM m hm) (hθU v hv) hc' hu (hzM m hm) hv hzc heq
  exact ⟨h1, h2, h3⟩

/-- An automorphism preserving two subgroups with trivial intersection fixes both factors of
an element of their product that it fixes. -/
theorem fixed_of_factorization {A B : Subgroup H} (hAB : A ⊓ B = ⊥) (θ : H ≃* H)
    (hθA : ∀ x ∈ A, θ x ∈ A) (hθB : ∀ x ∈ B, θ x ∈ B) {a b : H} (ha : a ∈ A) (hb : b ∈ B)
    (h : θ (a * b) = a * b) : θ a = a ∧ θ b = b := by
  rw [map_mul] at h
  have hmem : a⁻¹ * θ a ∈ A ⊓ B := by
    refine Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem ha) (hθA a ha), ?_⟩
    have : a⁻¹ * θ a = b * (θ b)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, h]
    rw [this]
    exact mul_mem hb (inv_mem (hθB b hb))
  rw [hAB, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  refine ⟨hmem.symm, ?_⟩
  rw [← hmem] at h
  exact mul_left_cancel h

end NormalFormFixed

end Langlands.GeneralLinear
