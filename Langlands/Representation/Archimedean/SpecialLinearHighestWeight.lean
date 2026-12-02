import Langlands.Representation.Archimedean.GLReynolds
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Highest weight vectors for representations of `𝔰𝔩_n(ℂ)`

Root vectors `E_ij` (`i ≠ j`), the diagonal elements `E_cc - E_00` and a grading element
`H₀ = diag(h_c)` with `[H₀, E_ij] = 2(j - i) E_ij` in `𝔰𝔩_n(ℂ)`; the decomposition of a
trace-zero matrix along them; and, for a finite-dimensional representation `σ` on a nonzero
space, a nonzero vector `v` killed by the `E_ij` with `i < j` on which `E_cc - E_00` acts by
`b_c - b_0`, where `b_c = Σ_{m ≥ c} a_m` for natural numbers `a_m`.
-/

noncomputable section

open scoped Matrix

set_option autoImplicit false

namespace Langlands.Archimedean.SpecialLinearWeights

open LieAlgebra.SpecialLinear (sl)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-! ### Elements of `𝔰𝔩_n(ℂ)` -/

/-- The elementary matrix `E_ij` as an element of `𝔰𝔩_n(ℂ)` if `i ≠ j`, and `0` if `i = j`. -/
def Eoff (i j : Fin n) : sl (Fin n) ℂ :=
  if h : i = j then 0 else LieAlgebra.SpecialLinear.single i j h 1

theorem val_Eoff (i j : Fin n) :
    (Eoff i j : Matrix (Fin n) (Fin n) ℂ) = if i = j then 0 else Matrix.single i j 1 := by
  unfold Eoff
  split_ifs <;> simp

/-- The index `0 : Fin n`, available as soon as `Fin n` has an element `c`. -/
def zeroIdx (c : Fin n) : Fin n := ⟨0, c.pos⟩

theorem zeroIdx_eq (c c' : Fin n) : zeroIdx c = zeroIdx c' := rfl

/-- `E_cc - E_00 ∈ 𝔰𝔩_n(ℂ)`. -/
def Ed (c : Fin n) : sl (Fin n) ℂ :=
  LieAlgebra.SpecialLinear.singleSubSingle c (zeroIdx c) 1

theorem val_Ed (c : Fin n) : (Ed c : Matrix (Fin n) (Fin n) ℂ) =
    Matrix.single c c 1 - Matrix.single (zeroIdx c) (zeroIdx c) 1 := by
  simp [Ed]

theorem val_Ed_diagonal (c : Fin n) : (Ed c : Matrix (Fin n) (Fin n) ℂ) =
    Matrix.diagonal fun i => Pi.single c (1 : ℂ) i - Pi.single (zeroIdx c) (1 : ℂ) i := by
  rw [val_Ed, ← Matrix.diagonal_single, ← Matrix.diagonal_single, Matrix.diagonal_sub]

/-- The diagonal entries `h_c = -2c + (2/n) Σ_d d` of the grading element `H₀`. -/
def hwt (n : ℕ) (c : Fin n) : ℂ := -2 * ((c : ℕ) : ℂ) + (∑ d : Fin n, 2 * ((d : ℕ) : ℂ)) / n

theorem sum_hwt : ∑ c : Fin n, hwt n c = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [hwt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, neg_mul, Finset.sum_neg_distrib]
    field_simp
    ring

/-- The grading element `H₀ = diag(h_c)` of trace zero. -/
def H0 (n : ℕ) : sl (Fin n) ℂ :=
  ⟨Matrix.diagonal (hwt n), by
    change Matrix.trace (Matrix.diagonal (hwt n)) = 0
    rw [Matrix.trace_diagonal, sum_hwt]⟩

theorem val_H0 : (H0 n : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (hwt n) := rfl

theorem coe_smul (r : ℂ) (X : sl (Fin n) ℂ) :
    ((r • X : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = r • (X : Matrix (Fin n) (Fin n) ℂ) :=
  rfl

theorem coe_add (X Y : sl (Fin n) ℂ) :
    ((X + Y : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = X + Y :=
  rfl

theorem coe_sub (X Y : sl (Fin n) ℂ) :
    ((X - Y : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = X - Y :=
  rfl

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → sl (Fin n) ℂ) :
    ((∑ i ∈ s, f i : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      ∑ i ∈ s, (f i : Matrix (Fin n) (Fin n) ℂ) :=
  map_sum (sl (Fin n) ℂ).toSubmodule.subtype f s

/-! ### Brackets -/

theorem lie_diag_Eoff (D : sl (Fin n) ℂ) (d : Fin n → ℂ)
    (hD : (D : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal d) (i j : Fin n) :
    ⁅D, Eoff i j⁆ = (d i - d j) • Eoff i j := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket, coe_smul, hD, val_Eoff]
  split_ifs with h
  · simp
  · ext a b
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases hab : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [and_self, ↓reduceIte]
      ring
    · simp [hab]

theorem lie_diag_diag (D D' : sl (Fin n) ℂ) (d d' : Fin n → ℂ)
    (hD : (D : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal d)
    (hD' : (D' : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal d') : ⁅D, D'⁆ = 0 := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket, hD, hD', Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  simp [mul_comm]

theorem hwt_sub (i j : Fin n) : hwt n i - hwt n j = 2 * (((j : ℕ) : ℂ) - ((i : ℕ) : ℂ)) := by
  simp only [hwt]
  ring

theorem lie_H0_Eoff (i j : Fin n) :
    ⁅H0 n, Eoff i j⁆ = (2 * (((j : ℕ) : ℂ) - ((i : ℕ) : ℂ))) • Eoff i j := by
  rw [lie_diag_Eoff (H0 n) (hwt n) val_H0, hwt_sub]

theorem lie_H0_Ed (c : Fin n) : ⁅H0 n, Ed c⁆ = 0 :=
  lie_diag_diag _ _ _ _ val_H0 (val_Ed_diagonal c)

theorem lie_Ed_Ed (c c' : Fin n) : ⁅Ed c, Ed c'⁆ = 0 :=
  lie_diag_diag _ _ _ _ (val_Ed_diagonal c) (val_Ed_diagonal c')

theorem val_Ed_sub_Ed (i j : Fin n) : ((Ed i - Ed j : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
    Matrix.diagonal fun c => Pi.single i (1 : ℂ) c - Pi.single j (1 : ℂ) c := by
  rw [coe_sub, val_Ed, val_Ed, ← Matrix.diagonal_single, ← Matrix.diagonal_single,
    ← Matrix.diagonal_single, ← Matrix.diagonal_single, zeroIdx_eq j i]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp
  · simp [Matrix.diagonal_apply_ne _ hab]

theorem lie_Eoff_Eoff {i j : Fin n} (h : i ≠ j) : ⁅Eoff i j, Eoff j i⁆ = Ed i - Ed j := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket, val_Eoff, val_Eoff, ite_eq_right h, ite_eq_right (Ne.symm h),
    Matrix.single_mul_single_same, Matrix.single_mul_single_same, val_Ed_sub_Ed,
    ← Matrix.diagonal_single, ← Matrix.diagonal_single, Matrix.diagonal_sub, mul_one]

/-! ### Decomposition of a trace-zero matrix -/

theorem decomp (X : sl (Fin n) ℂ) :
    X = ∑ i, ∑ j, (X : Matrix (Fin n) (Fin n) ℂ) i j • Eoff i j +
      ∑ c, (X : Matrix (Fin n) (Fin n) ℂ) c c • Ed c := by
  have htr : Matrix.trace (X : Matrix (Fin n) (Fin n) ℂ) = 0 := X.2
  apply Subtype.ext
  simp only [coe_add, coe_sum, coe_smul]
  ext a b
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : ∀ i j : Fin n, (X : Matrix (Fin n) (Fin n) ℂ) i j *
      (Eoff i j : Matrix (Fin n) (Fin n) ℂ) a b =
      if i = a then (if j = b then (if a = b then 0 else (X : Matrix (Fin n) (Fin n) ℂ) a b)
        else 0) else 0 := by
    intro i j
    rw [val_Eoff]
    by_cases hia : i = a
    · by_cases hjb : j = b
      · subst hia hjb
        by_cases hij : i = j <;> simp [hij]
      · by_cases hij : i = j <;> simp [hij, hjb]
    · by_cases hij : i = j
      · subst hij
        simp [hia]
      · simp [hij, hia]
  have h2 : ∀ c : Fin n, (X : Matrix (Fin n) (Fin n) ℂ) c c *
      (Ed c : Matrix (Fin n) (Fin n) ℂ) a b =
      (if c = a then (if a = b then (X : Matrix (Fin n) (Fin n) ℂ) a a else 0) else 0) -
      (X : Matrix (Fin n) (Fin n) ℂ) c c *
        (if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then 1 else 0) := by
    intro c
    rw [val_Ed, Matrix.sub_apply, mul_sub]
    congr 1
    · by_cases hca : c = a
      · subst hca
        by_cases hcb : c = b
        · subst hcb; simp
        · simp [hcb]
      · simp [hca]
    · congr 1
      simp only [Matrix.single_apply, zeroIdx, Fin.ext_iff]
      by_cases h : (a : ℕ) = 0 ∧ (b : ℕ) = 0
      · rw [ite_eq_left ⟨h.1.symm, h.2.symm⟩, ite_eq_left h]
      · rw [ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), ite_eq_right h]
  simp only [h1, h2, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have htr' : ∑ c : Fin n, (X : Matrix (Fin n) (Fin n) ℂ) c c = 0 := htr
  rw [htr', zero_mul, sub_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-! ### Lie homomorphisms into endomorphisms -/

section Hom

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem map_lie_eq (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (X Y : L) :
    ρ X * ρ Y - ρ Y * ρ X = ρ ⁅X, Y⁆ := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]

theorem commute_of_lie_eq_zero (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) {X Y : L} (h : ⁅X, Y⁆ = 0) :
    Commute (ρ X) (ρ Y) := by
  have := map_lie_eq ρ X Y
  rw [h, map_zero, sub_eq_zero] at this
  exact this

/-- If `[A, B] = κ B` and `A u = c u`, then `A (B u) = (c + κ) B u`. -/
theorem eigen_shift {A B : Module.End ℂ V} {κ c : ℂ} (h : A * B - B * A = κ • B) {u : V}
    (hu : A u = c • u) : A (B u) = (c + κ) • B u := by
  have := LinearMap.congr_fun h u
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hu, map_smul,
    LinearMap.smul_apply, sub_eq_iff_eq_add] at this
  rw [this, add_smul, add_comm]

end Hom

/-! ### Common eigenvectors -/

/-- A commuting finite family of endomorphisms of a finite-dimensional complex space, all
preserving a nonzero subspace `S`, has a common eigenvector in `S`. -/
theorem exists_common_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ι : Type*} [DecidableEq ι] (T : ι → Module.End ℂ V)
    (hT : ∀ i j, Commute (T i) (T j)) (s : Finset ι) :
    ∀ S : Submodule ℂ V, S ≠ ⊥ → (∀ i ∈ s, ∀ u ∈ S, T i u ∈ S) →
      ∃ v ∈ S, v ≠ 0 ∧ ∀ i ∈ s, ∃ μ : ℂ, T i v = μ • v := by
  induction s using Finset.induction_on with
  | empty =>
    intro S hS _
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    exact ⟨v, hv, hv0, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    intro S hS hST
    have hSa : ∀ u ∈ S, T a u ∈ S := hST a (Finset.mem_insert_self a s)
    have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T a).restrict hSa)
    obtain ⟨⟨u, huS⟩, hu⟩ := hμ.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hu
    have hTu : T a u = μ • u := by
      have := congrArg Subtype.val hu.1
      simpa using this
    have hu0 : u ≠ 0 := fun h => hu.2 (Subtype.ext h)
    set S' : Submodule ℂ V := S ⊓ (T a).eigenspace μ
    have hS' : S' ≠ ⊥ := by
      intro h
      have : u ∈ S' := ⟨huS, Module.End.mem_eigenspace_iff.mpr hTu⟩
      rw [h, Submodule.mem_bot] at this
      exact hu0 this
    have hST' : ∀ i ∈ s, ∀ y ∈ S', T i y ∈ S' := by
      intro i hi y hy
      refine Submodule.mem_inf.mpr ⟨hST i (Finset.mem_insert_of_mem hi) y hy.1, ?_⟩
      rw [Module.End.mem_eigenspace_iff]
      have hy2 : T a y = μ • y := Module.End.mem_eigenspace_iff.mp hy.2
      rw [← Module.End.mul_apply, (hT a i).eq, Module.End.mul_apply, hy2, map_smul]
    obtain ⟨v, hvS', hv0, hv⟩ := ih S' hS' hST'
    refine ⟨v, hvS'.1, hv0, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨μ, Module.End.mem_eigenspace_iff.mp hvS'.2⟩
    · exact hv i hi

/-! ### Highest weight vectors -/

/-- `b_c = Σ_{m ≥ c} a_m`. -/
def wsum (a : Fin n → ℕ) (c : Fin n) : ℂ :=
  ∑ m : Fin n, if (c : ℕ) ≤ (m : ℕ) then (a m : ℂ) else 0

theorem wsum_sub_wsum (a : Fin n → ℕ) (c c' : Fin n) (h : (c' : ℕ) = (c : ℕ) + 1) :
    wsum a c - wsum a c' = a c := by
  rw [wsum, wsum, ← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · simp [h]
  · intro m _ hm
    have : (m : ℕ) ≠ (c : ℕ) := fun h' => hm (Fin.ext h')
    by_cases h1 : (c : ℕ) ≤ (m : ℕ)
    · rw [ite_eq_left h1, ite_eq_left (by omega), sub_self]
    · rw [ite_eq_right h1, ite_eq_right (by omega), sub_self]
  · simp

/-- **Highest weight vector.** A finite-dimensional representation of `𝔰𝔩_n(ℂ)` on a nonzero
space has a nonzero vector `v` killed by every `E_ij` with `i < j`, on which `E_cc - E_00` acts
by `b_c - b_0` with `b_c = Σ_{m ≥ c} a_m` for some natural numbers `a_m`. -/
theorem exists_highestWeight {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [Nontrivial F] (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F) :
    ∃ v : F, v ≠ 0 ∧ (∀ i j : Fin n, i < j → σ (Eoff i j) v = 0) ∧
      ∃ a : Fin n → ℕ, ∀ c : Fin n, σ (Ed c) v = (wsum a c - wsum a (zeroIdx c)) • v := by
  classical
  -- an eigenvalue `c₀` of `σ(H₀)` of maximal real part
  obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue (σ (H0 n))
  have hfin := Module.End.finite_hasEigenvalue (σ (H0 n))
  obtain ⟨c₀, hc₀, hmax⟩ := hfin.toFinset.exists_max_image Complex.re
    ⟨μ₀, hfin.mem_toFinset.mpr hμ₀⟩
  rw [Set.Finite.mem_toFinset] at hc₀
  set S := (σ (H0 n)).eigenspace c₀ with hSdef
  -- raising operators kill the eigenspace `S`
  have hup : ∀ i j : Fin n, i < j → ∀ u ∈ S, σ (Eoff i j) u = 0 := by
    intro i j hij u hu
    by_contra hne
    have hu' : σ (H0 n) u = c₀ • u := Module.End.mem_eigenspace_iff.mp hu
    have hrel : σ (H0 n) * σ (Eoff i j) - σ (Eoff i j) * σ (H0 n) =
        (2 * (((j : ℕ) : ℂ) - ((i : ℕ) : ℂ))) • σ (Eoff i j) := by
      rw [map_lie_eq, lie_H0_Eoff, map_smul]
    have hsh := eigen_shift hrel hu'
    have hev : (σ (H0 n)).HasEigenvalue (c₀ + 2 * (((j : ℕ) : ℂ) - ((i : ℕ) : ℂ))) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hsh, hne⟩)
    have hle := hmax _ (hfin.mem_toFinset.mpr hev)
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have hij'' : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij'
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.natCast_re,
      Complex.sub_im, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] at hle
    linarith
  -- a common eigenvector of the `σ(E_cc - E_00)` in `S`
  have hSne : S ≠ ⊥ := hc₀
  have hcomm : ∀ c c' : Fin n, Commute (σ (Ed c)) (σ (Ed c')) := fun c c' =>
    commute_of_lie_eq_zero σ (lie_Ed_Ed c c')
  have hstab : ∀ c ∈ (Finset.univ : Finset (Fin n)), ∀ u ∈ S, σ (Ed c) u ∈ S := by
    intro c _ u hu
    rw [Module.End.mem_eigenspace_iff] at hu ⊢
    rw [← Module.End.mul_apply, (commute_of_lie_eq_zero σ (lie_H0_Ed c)).eq,
      Module.End.mul_apply, hu, map_smul]
  obtain ⟨v, hvS, hv0, hμ⟩ :=
    exists_common_eigenvector (fun c => σ (Ed c)) hcomm Finset.univ S hSne hstab
  choose μ hμ using fun c => hμ c (Finset.mem_univ c)
  -- `𝔰𝔩₂` integrality of the simple coroots
  have hnat : ∀ m : Fin n, ∀ hm : (m : ℕ) + 1 < n, ∃ k : ℕ, μ m - μ ⟨(m : ℕ) + 1, hm⟩ = k := by
    intro m hm
    set m' : Fin n := ⟨(m : ℕ) + 1, hm⟩ with hm'def
    have hmm' : m ≠ m' := by
      intro h
      have := congrArg Fin.val h
      simp [m'] at this
    have hlt : m < m' := by
      rw [Fin.lt_def]
      simp [m']
    have hd : ((Ed m - Ed m' : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal fun c => Pi.single m (1 : ℂ) c - Pi.single m' (1 : ℂ) c :=
      val_Ed_sub_Ed m m'
    have h1 : σ (Eoff m m') * σ (Eoff m' m) - σ (Eoff m' m) * σ (Eoff m m') =
        σ (Ed m - Ed m') := by
      rw [map_lie_eq, lie_Eoff_Eoff hmm']
    have h2 : σ (Ed m - Ed m') * σ (Eoff m m') - σ (Eoff m m') * σ (Ed m - Ed m') =
        2 • σ (Eoff m m') := by
      have hc : ((Pi.single m (1 : ℂ) : Fin n → ℂ) m - (Pi.single m' (1 : ℂ) : Fin n → ℂ) m) -
          ((Pi.single m (1 : ℂ) : Fin n → ℂ) m' - (Pi.single m' (1 : ℂ) : Fin n → ℂ) m') = 2 := by
        simp [hmm', Ne.symm hmm']
        norm_num
      rw [map_lie_eq, lie_diag_Eoff _ _ hd, map_smul, hc, two_smul, two_nsmul]
    have h3 : σ (Ed m - Ed m') * σ (Eoff m' m) - σ (Eoff m' m) * σ (Ed m - Ed m') =
        -(2 • σ (Eoff m' m)) := by
      have hc : ((Pi.single m (1 : ℂ) : Fin n → ℂ) m' - (Pi.single m' (1 : ℂ) : Fin n → ℂ) m') -
          ((Pi.single m (1 : ℂ) : Fin n → ℂ) m - (Pi.single m' (1 : ℂ) : Fin n → ℂ) m) = -2 := by
        simp [hmm', Ne.symm hmm']
        norm_num
      rw [map_lie_eq, lie_diag_Eoff _ _ hd, map_smul, hc, neg_smul, two_smul, two_nsmul]
    have hh : σ (Ed m - Ed m') v = (μ m - μ m') • v := by
      rw [map_sub, LinearMap.sub_apply, hμ, hμ, sub_smul]
    exact (GLReynolds.sl2_nat h1 h2 h3 hv0 hh (hup m m' hlt v hvS)).1
  choose k hk using hnat
  let a : Fin n → ℕ := fun m => if hm : (m : ℕ) + 1 < n then k m hm else 0
  have hμz : ∀ c : Fin n, μ (zeroIdx c) = 0 := by
    intro c
    have h0 : Ed (zeroIdx c) = 0 := by
      apply Subtype.ext
      rw [val_Ed, zeroIdx_eq (zeroIdx c) c, sub_self]
      rfl
    have := hμ (zeroIdx c)
    rw [h0, map_zero, LinearMap.zero_apply] at this
    exact (smul_eq_zero.mp this.symm).resolve_right hv0
  have hμa : ∀ t : ℕ, ∀ c : Fin n, (c : ℕ) = t → μ c = wsum a c - wsum a (zeroIdx c) := by
    intro t
    induction t with
    | zero =>
      intro c hc
      have h1 : c = zeroIdx c := Fin.ext hc
      have h2 : μ c = 0 := by rw [h1]; exact hμz _
      rw [h2, ← h1, sub_self]
    | succ t ih =>
      intro c hc
      have ht : t < n := by have := c.isLt; omega
      set cp : Fin n := ⟨t, ht⟩
      have hcp : (cp : ℕ) + 1 < n := by have := c.isLt; simp [cp]; omega
      have hcc : (⟨(cp : ℕ) + 1, hcp⟩ : Fin n) = c := Fin.ext (by simp [cp, hc])
      have hkc := hk cp hcp
      rw [hcc] at hkc
      have hac : (a cp : ℂ) = k cp hcp := by simp [a, hcp]
      have hws := wsum_sub_wsum a cp c (by simp [cp, hc])
      rw [ih cp rfl, zeroIdx_eq cp c] at hkc
      rw [← hac, ← hws] at hkc
      linear_combination -hkc
  exact ⟨v, hv0, fun i j hij => hup i j hij v hvS, a, fun c => by rw [hμ, hμa _ c rfl]⟩

end Langlands.Archimedean.SpecialLinearWeights
