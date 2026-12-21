import Langlands.Stabilization.Coefficient.EvenGLFixed
import Langlands.GroupScheme.SymplecticMatrix.Darboux
import Langlands.GroupScheme.SymplecticMatrix.Generation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import Mathlib.Topology.Instances.Matrix

/-! # Connectedness and the scalar centralizer of the pinned symplectic group -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Parameter Shimura.KottwitzDual Matrix Polynomial

section GeneralLinear

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- A family of invertible complex matrices is continuous as soon as the family of
underlying matrices is continuous: matrix inversion is continuous at invertible matrices. -/
theorem continuous_GL_of_continuous_val {X : Type*} [TopologicalSpace X] {f : X → GL l ℂ}
    (hf : Continuous fun x => (f x : Matrix l l ℂ)) : Continuous f := by
  rw [Units.continuous_iff]
  refine ⟨hf, ?_⟩
  have h : (fun x => (((f x)⁻¹ : GL l ℂ) : Matrix l l ℂ)) = fun x => (f x : Matrix l l ℂ)⁻¹ :=
    funext fun x => GeneralLinearGroup.coe_inv (f x)
  rw [h]
  refine continuous_iff_continuousAt.2 fun x => (continuousAt_matrix_inv _ ?_).comp hf.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (isUnits_det_units (f x)).ne_zero

/-- `GL_l(ℂ)` is connected: an invertible `g` is joined to `1` by the complex line
`t ↦ 1 + t (g - 1)` with the finitely many zeros of its determinant removed. -/
theorem connectedSpace_GL : ConnectedSpace (GL l ℂ) := by
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨1, Set.eq_univ_of_forall fun g => ?_⟩
  set A : Matrix l l ℂ := (g : Matrix l l ℂ) - 1 with hA
  set p : ℂ[X] := det (1 + (X : ℂ[X]) • A.map C) with hpdef
  have hp : ∀ t : ℂ, p.eval t = det (1 + t • A) := by
    intro t
    rw [hpdef, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [one_apply_ne hij]; ring
  have hp0 : p ≠ 0 := by
    intro h
    have := hp 0
    rw [h] at this
    simp at this
  set S : Set ℂ := {t | p.IsRoot t}ᶜ with hS
  have hSc : IsConnected S :=
    (Polynomial.finite_setOfPred_isRoot hp0).countable.isConnected_compl_of_one_lt_rank
      (by simp)
  have hdet : ∀ t ∈ S, det (1 + t • A) ≠ 0 := fun t ht => by
    rw [← hp]
    exact ht
  let f : S → GL l ℂ := fun t => GeneralLinearGroup.mkOfDetNeZero _ (hdet t t.2)
  have hf : Continuous f := continuous_GL_of_continuous_val (by
    change Continuous fun t : S => 1 + (t : ℂ) • A
    fun_prop)
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSc
  have h0 : (0 : ℂ) ∈ S := by
    simp [hS, IsRoot, hp]
  have h1 : (1 : ℂ) ∈ S := by
    simp only [hS, Set.mem_compl_iff, Set.mem_ofPred_eq, IsRoot, hp, one_smul, hA,
      add_sub_cancel]
    exact (isUnits_det_units g).ne_zero
  have hsub : Set.range f ⊆ connectedComponent (f ⟨0, h0⟩) :=
    (isConnected_range hf).isPreconnected.subset_connectedComponent (Set.mem_range_self _)
  have e0 : f ⟨0, h0⟩ = 1 := by
    ext : 1
    simp [f]
  have e1 : f ⟨1, h1⟩ = g := by
    ext : 1
    simp [f, hA]
  rw [← e0, ← e1]
  exact hsub (Set.mem_range_self _)

end GeneralLinear

/-! ### The fixed points of the twist -/

/-- `θ(g) = g` exactly when `g J ᵗg = J`. -/
theorem twist_eq_self_iff_mem_pinnedSymplectic (n : ℕ) (g : ComplexGL n) :
    twist n ℂ g = g ↔ g ∈ pinnedSymplectic n := by
  have hT : (((transposeInv n ℂ g)⁻¹ : ComplexGL n) : Matrix (Fin n) (Fin n) ℂ) =
      (g : Matrix (Fin n) (Fin n) ℂ)ᵀ := rfl
  rw [twist_apply, mul_inv_eq_iff_eq_mul, eq_comm, ← mul_inv_eq_iff_eq_mul, Units.ext_iff,
    Units.val_mul, Units.val_mul, hT]
  rfl

/-! ### The alternating antidiagonal matrix -/

section Alternating

variable {n : ℕ}

/-- For even `n` the signed antidiagonal matrix is antisymmetric. -/
theorem signedAntidiagonal_transpose_eq_neg (hn : Even n) :
    (signedAntidiagonal n ℂ)ᵀ = -signedAntidiagonal n ℂ := by
  ext k l
  simp only [transpose_apply, signedAntidiagonal, Matrix.neg_apply]
  by_cases h : l = Fin.rev k
  · subst h
    simp only [Fin.rev_rev, ite_true]
    rw [Fin.val_rev, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (k : ℕ)]
    obtain ⟨m, rfl⟩ := hn
    have hk := k.2
    have : ((m + m - (k + 1)) % 2 = 0 ∧ (k : ℕ) % 2 = 1) ∨
        ((m + m - (k + 1)) % 2 = 1 ∧ (k : ℕ) % 2 = 0) := by omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · have h' : ¬ k = Fin.rev l := fun e => h (by rw [e, Fin.rev_rev])
    simp only [h, h', ite_false, neg_zero]

/-- For even `n` the signed antidiagonal matrix has zero diagonal. -/
theorem signedAntidiagonal_apply_self (hn : Even n) (k : Fin n) : signedAntidiagonal n ℂ k k = 0 := by
  have h : ¬ k = Fin.rev k := by
    intro e
    have := congrArg Fin.val e
    rw [Fin.val_rev] at this
    obtain ⟨m, rfl⟩ := hn
    have hk := k.2
    omega
  simp [signedAntidiagonal, h]

/-- The signed antidiagonal matrix is invertible. -/
theorem det_signedAntidiagonal_ne_zero : (signedAntidiagonal n ℂ).det ≠ 0 :=
  (isUnits_det_units (signedAntidiagonalUnit n ℂ)).ne_zero

/-- A matrix preserving the alternating antidiagonal form is invertible. -/
theorem det_ne_zero_of_mul_mul_transpose {h : Matrix (Fin n) (Fin n) ℂ}
    (hh : h * signedAntidiagonal n ℂ * hᵀ = signedAntidiagonal n ℂ) : h.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det hh
  rw [det_mul, det_mul, h0, zero_mul, zero_mul] at this
  exact det_signedAntidiagonal_ne_zero this.symm

end Alternating

/-! ### Transport to the standard symplectic group -/

section Transport

open GroupScheme.SymplecticMatrix

variable {n k : ℕ} {P : Matrix (Fin k ⊕ Fin k) (Fin n) ℂ} {P' : Matrix (Fin n) (Fin k ⊕ Fin k) ℂ}

/-- If `P C ᵗP = J` for the alternating antidiagonal `C` and `P'` is inverse to `P`, then
`P' M P` preserves `C` for every standard symplectic `M`. -/
theorem pinned_of_mem_symplecticGroup (h₁ : P * P' = 1) (h₂ : P' * P = 1)
    (hJ : P * signedAntidiagonal n ℂ * Pᵀ = J (Fin k) ℂ)
    {M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ} (hM : M ∈ symplecticGroup (Fin k) ℂ) :
    P' * M * P * signedAntidiagonal n ℂ * (P' * M * P)ᵀ = signedAntidiagonal n ℂ := by
  rw [← mul_mul_mem_symplecticGroup_iff h₂ hJ]
  have h : P * (P' * M * P) * P' = M := by
    simp only [← Matrix.mul_assoc, h₁, Matrix.one_mul]
    rw [Matrix.mul_assoc, h₁, Matrix.mul_one]
  rw [h]
  exact hM

end Transport

open GroupScheme.SymplecticMatrix in
/-- For even `n` the pinned symplectic group is the continuous image of
`M_k(ℂ) × M_k(ℂ) × GL_k(ℂ) × M_k(ℂ)` under the big-cell parametrization, transported by a
Darboux basis; hence it is connected. -/
theorem isConnected_pinnedSymplectic {n : ℕ} (hn : Even n) :
    IsConnected (pinnedSymplectic n) := by
  obtain ⟨k, P, P', h₁, h₂, hJ⟩ := exists_mul_mul_transpose_eq_J (signedAntidiagonal n ℂ)
    (signedAntidiagonal_transpose_eq_neg hn) (signedAntidiagonal_apply_self hn) det_signedAntidiagonal_ne_zero
  let cell : Matrix (Fin k) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ × GL (Fin k) ℂ ×
      Matrix (Fin k) (Fin k) ℂ → Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := fun x =>
    upper (x.1 + x.1ᵀ) * lower (x.2.1 + x.2.1ᵀ) * levi x.2.2.1 * upper (x.2.2.2 + x.2.2.2ᵀ)
  have hcell : ∀ x, cell x ∈ symplecticGroup (Fin k) ℂ := fun x =>
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
      (upper_mem (isSymm_add_transpose_self _)) (lower_mem (isSymm_add_transpose_self _)))
      (levi_mem _)) (upper_mem (isSymm_add_transpose_self _))
  let ψ : Matrix (Fin k) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ × GL (Fin k) ℂ ×
      Matrix (Fin k) (Fin k) ℂ → ComplexGL n := fun x =>
    GeneralLinearGroup.mkOfDetNeZero (P' * cell x * P)
      (det_ne_zero_of_mul_mul_transpose (pinned_of_mem_symplecticGroup h₁ h₂ hJ (hcell x)))
  have hψ : Continuous ψ := continuous_GL_of_continuous_val (by
    change Continuous fun x => P' * cell x * P
    simp only [cell, upper, lower, levi]
    fun_prop)
  have hrange : Set.range ψ = pinnedSymplectic n := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      exact pinned_of_mem_symplecticGroup h₁ h₂ hJ (hcell x)
    · intro hg
      have hM : P * (g : Matrix (Fin n) (Fin n) ℂ) * P' ∈ symplecticGroup (Fin k) ℂ :=
        (mul_mul_mem_symplecticGroup_iff h₂ hJ _).2 hg
      obtain ⟨X, Z, Y, hX, hZ, hY, A, hfac⟩ := exists_eq_upper_mul_lower_mul_levi_mul_upper hM
      have half : ∀ S : Matrix (Fin k) (Fin k) ℂ, S.IsSymm →
          (1 / 2 : ℂ) • S + ((1 / 2 : ℂ) • S)ᵀ = S := by
        intro S hS
        rw [transpose_smul, hS.eq, ← add_smul]
        norm_num
      refine ⟨((1 / 2 : ℂ) • X, (1 / 2 : ℂ) • Z, A, (1 / 2 : ℂ) • Y), ?_⟩
      ext : 1
      change P' * cell _ * P = _
      simp only [cell, half X hX, half Z hZ, half Y hY]
      rw [← hfac]
      simp only [← Matrix.mul_assoc, h₂, Matrix.one_mul]
      rw [Matrix.mul_assoc, h₂, Matrix.mul_one]
  rw [← hrange]
  have : ConnectedSpace (Matrix (Fin k) (Fin k) ℂ) :=
    inferInstanceAs (ConnectedSpace (Fin k → Fin k → ℂ))
  have : ConnectedSpace (GL (Fin k) ℂ) := connectedSpace_GL
  exact isConnected_range hψ

open GroupScheme.SymplecticMatrix in
/-- For positive even `n`, the centralizer of the pinned symplectic group in `GL_n(ℂ)` is the
group of scalar matrices. -/
theorem mem_centralizer_pinnedSymplectic_iff {n : ℕ} (hn : 0 < n) (he : Even n)
    (g : ComplexGL n) :
    g ∈ Subgroup.centralizer (pinnedSymplectic n) ↔
      ∃ z : ℂˣ, g = GeneralLinearGroup.scalar (Fin n) z := by
  constructor
  · intro hg
    rw [Subgroup.mem_centralizer_iff] at hg
    obtain ⟨k, P, P', h₁, h₂, hJ⟩ := exists_mul_mul_transpose_eq_J (signedAntidiagonal n ℂ)
      (signedAntidiagonal_transpose_eq_neg he) (signedAntidiagonal_apply_self he)
      det_signedAntidiagonal_ne_zero
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    have hmemE : ∀ v, v ∈ f.eigenspace μ ↔ (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = μ • v :=
      fun v => by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    have hstab : ∀ h ∈ pinnedSymplectic n, ∀ v ∈ f.eigenspace μ,
        (h : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ f.eigenspace μ := by
      intro h hh v hv
      rw [hmemE] at hv ⊢
      have hc := congrArg Units.val (hg h hh)
      rw [Units.val_mul, Units.val_mul] at hc
      rw [mulVec_mulVec, ← hc, ← mulVec_mulVec, hv, mulVec_smul]
    let W : Submodule ℂ (Fin k ⊕ Fin k → ℂ) := (f.eigenspace μ).map (Matrix.mulVecLin P)
    have hW : ∀ M ∈ symplecticGroup (Fin k) ℂ, ∀ w ∈ W, M *ᵥ w ∈ W := by
      rintro M hM _ ⟨v, hv, rfl⟩
      have hpin := pinned_of_mem_symplecticGroup h₁ h₂ hJ hM
      let h : ComplexGL n :=
        GeneralLinearGroup.mkOfDetNeZero _ (det_ne_zero_of_mul_mul_transpose hpin)
      refine ⟨(P' * M * P) *ᵥ v, hstab h hpin v hv, ?_⟩
      simp only [mulVecLin_apply, mulVec_mulVec]
      congr 1
      simp only [← Matrix.mul_assoc, h₁, Matrix.one_mul]
    have hW0 : W ≠ ⊥ := by
      obtain ⟨v, hvE, hv0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.1 hμ)
      intro hbot
      have hPv : P *ᵥ v ∈ W := ⟨v, hvE, rfl⟩
      rw [hbot, Submodule.mem_bot] at hPv
      apply hv0
      have := congrArg (fun w => P' *ᵥ w) hPv
      simpa [mulVec_mulVec, h₂] using this
    have htop := eq_top_of_forall_mulVec_mem W hW hW0
    have hall : ∀ v, v ∈ f.eigenspace μ := by
      intro v
      have hPv : P *ᵥ v ∈ W := by
        rw [htop]
        exact Submodule.mem_top
      obtain ⟨e, he, hev⟩ := hPv
      have hev' : e = v := by
        have := congrArg (fun w => P' *ᵥ w) hev
        simpa [mulVecLin_apply, mulVec_mulVec, h₂] using this
      exact hev' ▸ he
    have hscalar : (g : Matrix (Fin n) (Fin n) ℂ) = Matrix.scalar (Fin n) μ := by
      ext i j
      have h1 := congrFun ((hmemE (Pi.single j 1)).1 (hall _)) i
      rw [mulVec_single_one, col_apply] at h1
      rw [h1]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      apply g.ne_zero
      rw [hscalar]
      simp
    exact ⟨Units.mk0 μ hμ0, Units.ext (by rw [hscalar]; rfl)⟩
  · rintro ⟨z, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    intro h _
    ext : 1
    simp only [Units.val_mul, GeneralLinearGroup.coe_scalar]
    exact (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).symm.eq

/-- **The pinned symplectic fixed group.** For positive even `n`, `GL_n(ℂ)` is connected, the
fixed points of Arthur's pinned involution are the matrices preserving the alternating
antidiagonal form, this group is connected, and its centralizer consists of the scalars. -/
theorem evenGLFixed : EvenGLFixedStatement := by
  intro n hn he
  exact ⟨connectedSpace_GL, twist_eq_self_iff_mem_pinnedSymplectic n, isConnected_pinnedSymplectic he,
    mem_centralizer_pinnedSymplectic_iff hn he⟩

end Langlands.Stabilization.Coefficient
