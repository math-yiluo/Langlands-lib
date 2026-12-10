import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Algebra.DirectSum.Module

/-!
# Locally finite symmetric operators

Let `E` be a complex inner product space (not necessarily complete) and `T` a linear operator on
`E` that is symmetric (`⟪T x, y⟫ = ⟪x, T y⟫`) and locally finite: every vector lies in a
finite-dimensional `T`-stable subspace. Then `E` is the algebraic direct sum of the eigenspaces of
`T` for real eigenvalues (`isInternal_eig`). We write `proj h μ` for the projection onto the
`μ`-eigenspace along the others and prove the elementary facts used for spectral estimates:
every vector is the finite sum of its components (`sum_proj`), the projections commute with every
operator commuting with `T` (`proj_comm`), and the quadratic form of `T` is bounded above (below)
by `s ‖x‖²` when `x` has no component of eigenvalue `> s` (`< s`).
-/

noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace ComplexConjugate

namespace Langlands.Analysis.LocallyFiniteSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Every vector lies in a finite-dimensional `T`-stable subspace. -/
def IsLocallyFinite (T : E →ₗ[ℂ] E) : Prop :=
  ∀ x : E, ∃ W : Submodule ℂ E, FiniteDimensional ℂ W ∧ x ∈ W ∧ ∀ w ∈ W, T w ∈ W

/-- The eigenspace of `T` for the real eigenvalue `μ`. -/
abbrev eig (T : E →ₗ[ℂ] E) (μ : ℝ) : Submodule ℂ E := Module.End.eigenspace T (μ : ℂ)

/-- `T` is symmetric and locally finite. -/
structure IsDiag (T : E →ₗ[ℂ] E) : Prop where
  symm : T.IsSymmetric
  locallyFinite : IsLocallyFinite T

variable {T : E →ₗ[ℂ] E}

/-- An operator that annihilates every vector by a nonzero polynomial is locally finite: `x`
lies in the `T`-stable span of `x, T x, …, Tᵐ x`. -/
theorem isLocallyFinite_of_poly (hT : ∀ x : E, ∃ (m : ℕ) (c : ℕ → ℂ), c m ≠ 0 ∧
    ∑ j ∈ Finset.range (m + 1), c j • (T ^ j) x = 0) : IsLocallyFinite T := by
  intro x
  obtain ⟨m, c, hcm, hc⟩ := hT x
  set W := Submodule.span ℂ (Set.range fun j : Fin (m + 1) => (T ^ (j : ℕ)) x) with hW
  have hgen : ∀ j : ℕ, j ≤ m → (T ^ j) x ∈ W := fun j hj =>
    Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  have e : ∀ j, T ((T ^ j) x) = (T ^ (j + 1)) x := fun j => by
    rw [pow_succ', Module.End.mul_apply]
  have htop : (T ^ (m + 1)) x ∈ W := by
    have h1 : T (∑ j ∈ Finset.range (m + 1), c j • (T ^ j) x) = 0 := by rw [hc, map_zero]
    rw [map_sum, Finset.sum_range_succ] at h1
    simp only [map_smul, e] at h1
    have h3 : c m • (T ^ (m + 1)) x = -∑ j ∈ Finset.range m, c j • (T ^ (j + 1)) x :=
      eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h1)
    have h2 : (T ^ (m + 1)) x = (c m)⁻¹ • (c m • (T ^ (m + 1)) x) := by
      rw [smul_smul, inv_mul_cancel₀ hcm, one_smul]
    rw [h2, h3]
    exact W.smul_mem _ (W.neg_mem (W.sum_mem fun j hj =>
      W.smul_mem _ (hgen _ (Finset.mem_range.mp hj))))
  refine ⟨W, FiniteDimensional.span_of_finite ℂ (Set.finite_range _), hgen 0 (Nat.zero_le _), ?_⟩
  have hle : W ≤ W.comap T := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show T ((T ^ (j : ℕ)) x) ∈ W
    rw [e]
    rcases Nat.lt_or_ge (j : ℕ) m with hj | hj
    · exact hgen _ hj
    · have : (j : ℕ) = m := le_antisymm (Nat.lt_succ_iff.mp j.2) hj
      rw [this]
      exact htop
  exact fun w hw => hle hw

theorem iSup_eig_eq_top (h : IsDiag T) : ⨆ μ : ℝ, eig T μ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨W, hWfin, hxW, hW⟩ := h.locallyFinite x
  let S : W →ₗ[ℂ] W := T.restrict hW
  have hS : S.IsSymmetric := fun u v => h.symm u v
  have htop : ⨆ μ : ℂ, Module.End.eigenspace S μ = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp hS.orthogonalComplement_iSup_eigenspaces_eq_bot
  have hx : (⟨x, hxW⟩ : W) ∈ ⨆ μ : ℂ, Module.End.eigenspace S μ := htop ▸ Submodule.mem_top
  have hmap : Submodule.map W.subtype (⨆ μ : ℂ, Module.End.eigenspace S μ) ≤
      ⨆ μ : ℝ, eig T μ := by
    rw [Submodule.map_iSup]
    refine iSup_le fun μ => ?_
    by_cases hμ : Module.End.eigenspace S μ = ⊥
    · rw [hμ, Submodule.map_bot]
      exact bot_le
    · have hreal : conj μ = μ := hS.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_iff.mpr hμ)
      have hμre : μ = ((μ.re : ℝ) : ℂ) := by
        rw [Complex.conj_eq_iff_re] at hreal
        exact hreal.symm
      refine le_trans ?_ (le_iSup (fun ν : ℝ => eig T ν) μ.re)
      rintro _ ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hu
      rw [Module.End.mem_eigenspace_iff]
      rw [← hμre]
      exact congrArg Subtype.val hu
  exact hmap ⟨_, hx, rfl⟩

theorem isInternal_eig (h : IsDiag T) : DirectSum.IsInternal (eig T) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((Module.End.eigenspaces_iSupIndep T).comp Complex.ofReal_injective) (iSup_eig_eq_top h)

open Classical in
/-- The projection onto the `μ`-eigenspace of `T` along the other eigenspaces. -/
def proj (h : IsDiag T) (μ : ℝ) : E →ₗ[ℂ] E :=
  (eig T μ).subtype ∘ₗ DirectSum.component ℂ ℝ (fun μ => eig T μ) μ ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (eig T)) (isInternal_eig h)).symm.toLinearMap

variable (h : IsDiag T)

theorem proj_mem (μ : ℝ) (x : E) : proj h μ x ∈ eig T μ :=
  Submodule.coe_mem _

theorem apply_proj (μ : ℝ) (x : E) : T (proj h μ x) = (μ : ℂ) • proj h μ x :=
  Module.End.mem_eigenspace_iff.mp (proj_mem h μ x)

open Classical in
theorem proj_apply (μ : ℝ) (x : E) : proj h μ x =
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap (eig T)) (isInternal_eig h)).symm x μ :
      E) := rfl

theorem proj_of_mem {μ : ℝ} {x : E} (hx : x ∈ eig T μ) : proj h μ x = x := by
  classical
  rw [proj_apply, DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem _ hx]

theorem proj_of_mem_ne {μ ν : ℝ} {x : E} (hx : x ∈ eig T μ) (hne : μ ≠ ν) : proj h ν x = 0 := by
  classical
  rw [proj_apply, show x = ((⟨x, hx⟩ : eig T μ) : E) from rfl,
    DirectSum.IsInternal.ofBijective_coeLinearMap_of_ne _ hne]
  rfl

/-- Every vector is the sum of its components over a finite set of eigenvalues. -/
theorem exists_finset_sum_proj (x : E) :
    ∃ s : Finset ℝ, (∀ μ ∉ s, proj h μ x = 0) ∧ x = ∑ μ ∈ s, proj h μ x := by
  classical
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (eig T)) (isInternal_eig h) with he
  refine ⟨(e.symm x).support, fun μ hμ => ?_, ?_⟩
  · rw [proj_apply, ← he, DFinsupp.notMem_support_iff.mp hμ]
    rfl
  · conv_lhs => rw [← e.apply_symm_apply x, ← DirectSum.sum_support_of (e.symm x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [proj_apply, ← he]
    exact DirectSum.coeLinearMap_of (eig T) μ _

theorem sum_proj_eq {x : E} (s : Finset ℝ) (hs : ∀ μ ∉ s, proj h μ x = 0) :
    ∑ μ ∈ s, proj h μ x = x := by
  classical
  obtain ⟨s₀, hs₀, hx⟩ := exists_finset_sum_proj h x
  have h1 := Finset.sum_subset (f := fun μ => proj h μ x) (Finset.subset_union_left (s₂ := s₀))
    (fun μ _ hμ => hs μ hμ)
  have h2 := Finset.sum_subset (f := fun μ => proj h μ x) (Finset.subset_union_right (s₁ := s))
    (fun μ _ hμ => hs₀ μ hμ)
  rw [h1, ← h2, ← hx]

/-- The projections commute with every operator commuting with `T`. -/
theorem proj_comm {S : E →ₗ[ℂ] E} (hS : ∀ x, S (T x) = T (S x)) (μ : ℝ) (x : E) :
    proj h μ (S x) = S (proj h μ x) := by
  classical
  obtain ⟨s, hs, hx⟩ := exists_finset_sum_proj h x
  have hmem : ∀ (ν : ℝ) (y : E), y ∈ eig T ν → S y ∈ eig T ν := by
    intro ν y hy
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    rw [← hS, hy, map_smul]
  conv_lhs => rw [hx]
  rw [map_sum, map_sum]
  by_cases hμ : μ ∈ s
  · rw [Finset.sum_eq_single μ]
    · rw [proj_of_mem h (hmem μ _ (proj_mem h μ x))]
    · intro ν _ hne
      exact proj_of_mem_ne h (hmem ν _ (proj_mem h ν x)) hne
    · intro h'
      exact absurd hμ h'
  · rw [hs μ hμ, map_zero]
    refine Finset.sum_eq_zero fun ν hν => ?_
    exact proj_of_mem_ne h (hmem ν _ (proj_mem h ν x)) (by rintro rfl; exact hμ hν)

include h in
/-- Eigenspaces for different eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_mem {μ ν : ℝ} (hne : μ ≠ ν) {u w : E} (hu : u ∈ eig T μ)
    (hw : w ∈ eig T ν) : ⟪u, w⟫_ℂ = 0 := by
  have h1 := h.symm u w
  rw [Module.End.mem_eigenspace_iff] at hu hw
  rw [hu, hw, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
  have h2 : ((μ : ℂ) - ν) * ⟪u, w⟫_ℂ = 0 := by rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h3) hne
  · exact h3

theorem inner_sum_smul_proj (s : Finset ℝ) (a : ℝ → ℂ) (x : E) :
    ⟪∑ μ ∈ s, a μ • proj h μ x, ∑ ν ∈ s, proj h ν x⟫_ℂ =
      ∑ μ ∈ s, conj (a μ) * ((‖proj h μ x‖ : ℂ) ^ 2) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [inner_sum, Finset.sum_eq_single μ]
  · rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    rfl
  · intro ν _ hne
    rw [inner_smul_left, inner_eq_zero_of_mem h (Ne.symm hne) (proj_mem h μ x) (proj_mem h ν x),
      mul_zero]
  · intro h'
    exact absurd hμ h'

/-- The norm square and the quadratic form of `T` in terms of the components. -/
theorem norm_sq_and_re_inner (x : E) : ∃ s : Finset ℝ, (∀ μ ∉ s, proj h μ x = 0) ∧
    ‖x‖ ^ 2 = ∑ μ ∈ s, ‖proj h μ x‖ ^ 2 ∧
    RCLike.re ⟪T x, x⟫_ℂ = ∑ μ ∈ s, μ * ‖proj h μ x‖ ^ 2 := by
  obtain ⟨s, hs, hx⟩ := exists_finset_sum_proj h x
  refine ⟨s, hs, ?_, ?_⟩
  · have e1 : ⟪x, x⟫_ℂ = ⟪∑ μ ∈ s, (1 : ℂ) • proj h μ x, ∑ ν ∈ s, proj h ν x⟫_ℂ := by
      simp only [one_smul]
      rw [← hx]
    rw [inner_sum_smul_proj] at e1
    rw [@norm_sq_eq_re_inner ℂ, e1]
    simp [map_sum, ← Complex.ofReal_pow]
  · have hTx : T x = ∑ μ ∈ s, (μ : ℂ) • proj h μ x := by
      conv_lhs => rw [hx]
      rw [map_sum]
      exact Finset.sum_congr rfl fun μ _ => apply_proj h μ x
    have e1 : ⟪T x, x⟫_ℂ = ⟪∑ μ ∈ s, (μ : ℂ) • proj h μ x, ∑ ν ∈ s, proj h ν x⟫_ℂ := by
      rw [← hx, hTx]
    rw [inner_sum_smul_proj] at e1
    rw [e1]
    simp [map_sum, ← Complex.ofReal_pow, Complex.conj_ofReal]

/-- If `x` has no component of eigenvalue `> s`, then `re ⟪T x, x⟫ ≤ s ‖x‖²`. -/
theorem re_inner_apply_le {s : ℝ} {x : E} (hx : ∀ μ, s < μ → proj h μ x = 0) :
    RCLike.re ⟪T x, x⟫_ℂ ≤ s * ‖x‖ ^ 2 := by
  obtain ⟨F, -, hn, hr⟩ := norm_sq_and_re_inner h x
  rw [hr, hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ => ?_
  rcases le_or_gt μ s with hμ | hμ
  · exact mul_le_mul_of_nonneg_right hμ (sq_nonneg _)
  · rw [hx μ hμ, norm_zero]
    simp

/-- If `x` has no component of eigenvalue `< s`, then `s ‖x‖² ≤ re ⟪T x, x⟫`. -/
theorem le_re_inner_apply {s : ℝ} {x : E} (hx : ∀ μ, μ < s → proj h μ x = 0) :
    s * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_ℂ := by
  obtain ⟨F, -, hn, hr⟩ := norm_sq_and_re_inner h x
  rw [hr, hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ => ?_
  rcases le_or_gt s μ with hμ | hμ
  · exact mul_le_mul_of_nonneg_right hμ (sq_nonneg _)
  · rw [hx μ hμ, norm_zero]
    simp

end Langlands.Analysis.LocallyFiniteSymmetric
