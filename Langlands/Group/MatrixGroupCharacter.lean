import Langlands.Group.MatrixGroupLieAlgebra
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Langlands.Group.MatrixTorusFixingInnerProof

/-! # Continuous characters of a connected matrix group trivial on a self-centralizing torus -/

open Matrix NormedSpace Langlands.LinearLieGroup
open Langlands.Group.AlgebraicMatrixPowers Langlands.GroupScheme.GeneralLinear
open Langlands.Group.MatrixGroupLieAlgebra
open scoped Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option autoImplicit false

namespace Langlands.Group.MatrixGroupCharacter

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

open Langlands.Group.MatrixTorusFixingInner (conjLinear)

theorem conjC_apply (t : GL (Fin n) ℂ) (X : Mat) :
    conjLinear t X = (t : Mat) * X * ((t⁻¹ : GL (Fin n) ℂ) : Mat) := rfl

theorem conjC_mul (t u : GL (Fin n) ℂ) (X : Mat) : conjLinear (t * u) X = conjLinear t (conjLinear u X) :=
  MatrixTorusFixingInner.conj_mul_left t u X

/-- If `p t p⁻¹` is the diagonal matrix `diag d`, the matrix `p⁻¹ E_{ik} p` is an eigenvector
of `Ad t` with eigenvalue `d i / d k`. -/
theorem conjC_eigenvector (t p : GL (Fin n) ℂ) (d : Fin n → ℂ)
    (hd : ((p * t * p⁻¹ : GL (Fin n) ℂ) : Mat) = diagonal d) (i k : Fin n) :
    conjLinear t (((p⁻¹ : GL (Fin n) ℂ) : Mat) * single i k 1 * (p : Mat)) =
      (d i / d k) • (((p⁻¹ : GL (Fin n) ℂ) : Mat) * single i k 1 * (p : Mat)) := by
  set P : Mat := (p : Mat)
  set P' : Mat := ((p⁻¹ : GL (Fin n) ℂ) : Mat)
  set Y : Mat := P' * single i k 1 * P
  have hPP' : P * P' = 1 := by
    simp only [P, P', ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hP'P : P' * P = 1 := by
    simp only [P, P', ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have ht : (t : Mat) = P' * diagonal d * P := by
    rw [← hd]
    simp only [P, P', Units.val_mul, ← mul_assoc, hP'P]
    rw [mul_assoc, mul_assoc, ← Units.val_mul p⁻¹ p, inv_mul_cancel, Units.val_one]
    simp
  have hdk : d k ≠ 0 := by
    set q : GL (Fin n) ℂ := p * t * p⁻¹
    have h1 : ((q⁻¹ : GL (Fin n) ℂ) : Mat) * (q : Mat) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hd] at h1
    have h2 := congrFun (congrFun h1 k) k
    rw [Matrix.mul_diagonal, Matrix.one_apply_eq] at h2
    exact right_ne_zero_of_mul_eq_one h2
  have hDE : diagonal d * single i k (1 : ℂ) = d i • single i k 1 := by
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split_ifs with h
    · rw [h.1]
    · simp
  have hED : single i k (1 : ℂ) * diagonal d = d k • single i k 1 := by
    ext a b
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split_ifs with h
    · rw [h.2]; ring
    · simp
  have htY : (t : Mat) * Y = d i • Y := by
    simp only [Y, ht]
    calc P' * diagonal d * P * (P' * single i k 1 * P)
        = P' * (diagonal d * single i k 1) * P := by
          simp only [mul_assoc]; rw [← mul_assoc P P', hPP', one_mul]
      _ = d i • Y := by rw [hDE]; simp only [Y, mul_smul_comm, smul_mul_assoc]
  have hYt : Y * (t : Mat) = d k • Y := by
    simp only [Y, ht]
    calc P' * single i k 1 * P * (P' * diagonal d * P)
        = P' * (single i k 1 * diagonal d) * P := by
          simp only [mul_assoc]; rw [← mul_assoc P P', hPP', one_mul]
      _ = d k • Y := by rw [hED]; simp only [Y, mul_smul_comm, smul_mul_assoc]
  have htt : (t : Mat) * ((t⁻¹ : GL (Fin n) ℂ) : Mat) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hYt' : Y * ((t⁻¹ : GL (Fin n) ℂ) : Mat) = (d k)⁻¹ • Y := by
    have : Y = Y * (t : Mat) * ((t⁻¹ : GL (Fin n) ℂ) : Mat) := by rw [mul_assoc, htt, mul_one]
    conv_rhs => rw [this, hYt, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hdk, one_smul]
  change (t : Mat) * Y * ((t⁻¹ : GL (Fin n) ℂ) : Mat) = (d i / d k) • Y
  rw [htY, smul_mul_assoc, hYt', smul_smul, div_eq_mul_inv]

/-- Conjugation by a diagonalizable invertible matrix is a diagonalizable endomorphism of the
matrix algebra: its eigenspaces span. -/
theorem iSup_eigenspace_conjC_eq_top (t p : GL (Fin n) ℂ) (d : Fin n → ℂ)
    (hd : ((p * t * p⁻¹ : GL (Fin n) ℂ) : Mat) = diagonal d) :
    ⨆ μ, Module.End.eigenspace (conjLinear t) μ = ⊤ := by
  rw [eq_top_iff]
  intro X _
  set P : Mat := (p : Mat)
  set P' : Mat := ((p⁻¹ : GL (Fin n) ℂ) : Mat)
  have hP'P : P' * P = 1 := by
    simp only [P, P', ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hX : X = ∑ i, ∑ k, ((P * X * P') i k) • (P' * single i k 1 * P) := by
    calc X = P' * (P * X * P') * P := by
          simp only [← mul_assoc]; rw [hP'P, one_mul, mul_assoc, hP'P, mul_one]
      _ = P' * (∑ i, ∑ k, single i k ((P * X * P') i k)) * P := by
          rw [← matrix_eq_sum_single]
      _ = ∑ i, ∑ k, ((P * X * P') i k) • (P' * single i k 1 * P) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          generalize (P * X * P') i k = c
          have hc : single i k c = c • single i k (1 : ℂ) := by
            rw [Matrix.smul_single, smul_eq_mul, mul_one]
          rw [hc, mul_smul_comm, smul_mul_assoc]
  rw [hX]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  exact Submodule.mem_iSup_of_mem (d i / d k)
    (Module.End.mem_eigenspace_iff.mpr (conjC_eigenvector t p d hd i k))

/-- **A continuous character of a connected matrix group that is trivial on the centralizer of
a diagonalizable subset is trivial.** Let `H ≤ GL_n(ℂ)` be connected and cut out by polynomial
equations, `T ⊆ H` a set of matrices simultaneously diagonalized by one `p`, and `φ : H → ℂˣ` a
continuous homomorphism that is trivial on every element of `H` commuting with all of `T`. Then
`φ` is trivial. -/
theorem eq_one_of_trivial_on_centralizer (H : Subgroup (GL (Fin n) ℂ))
    (hH : IsPolynomiallyDefined H) (hconn : IsConnected (H : Set (GL (Fin n) ℂ)))
    (T : Set (GL (Fin n) ℂ)) (hTH : T ⊆ H) (p : GL (Fin n) ℂ)
    (hp : ∀ t ∈ T, ∃ d : Fin n → ℂ, ((p * t * p⁻¹ : GL (Fin n) ℂ) : Mat) = diagonal d)
    (φ : H →* ℂˣ) (hφ : Continuous fun x => (φ x : ℂ))
    (hcent : ∀ g (hg : g ∈ H), (∀ t ∈ T, Commute g t) → φ ⟨g, hg⟩ = 1) :
    φ = 1 := by
  classical
  have hHc : IsClosed (H : Set (GL (Fin n) ℂ)) := isClosed_of_isPolynomiallyDefined hH
  let K : Subgroup (GL (Fin n) ℂ) := φ.ker.map H.subtype
  have hmemK : ∀ g (hg : g ∈ H), φ ⟨g, hg⟩ = 1 → g ∈ K := fun g hg h => ⟨⟨g, hg⟩, h, rfl⟩
  have hKc : IsClosed (K : Set (GL (Fin n) ℂ)) := by
    have hKe : (K : Set (GL (Fin n) ℂ)) =
        Subtype.val '' ((fun x : H => (φ x : ℂ)) ⁻¹' {1}) := by
      ext g
      simp only [K, Subgroup.coe_map, Subgroup.coe_subtype, Set.mem_image, SetLike.mem_coe,
        MonoidHom.mem_ker, Set.mem_preimage, Set.mem_singleton_iff, Units.val_eq_one]
    rw [hKe]
    exact hHc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage hφ)
  have hTcomm : ∀ t ∈ T, ∀ u ∈ T, Commute t u := by
    intro t ht u hu
    obtain ⟨d, hd⟩ := hp t ht
    obtain ⟨e, he⟩ := hp u hu
    rw [← Commute.conj_iff p]
    generalize p * t * p⁻¹ = q at hd ⊢
    generalize p * u * p⁻¹ = r at he ⊢
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hd, he, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  let N := lieSubmodule K hKc
  -- an eigenvector of some `Ad t` with eigenvalue `μ ≠ 1` lies in the Lie algebra of the kernel
  have heig : ∀ t ∈ T, ∀ μ : ℂ, μ ≠ 1 → ∀ Y ∈ lieAlgebra H hH, conjLinear t Y = μ • Y → Y ∈ N := by
    intro t ht μ hμ Y hY hYμ s
    let g : ℂ → GL (Fin n) ℂ := fun w => expUnit Mat (w • Y)
    have hg : ∀ w, g w ∈ H := fun w => expUnit_complex_smul_mem hY w
    let ψ : ℂ → ℂˣ := fun w => φ ⟨g w, hg w⟩
    have hadd : ∀ w w', ψ (w + w') = ψ w * ψ w' := by
      intro w w'
      have hgw : g (w + w') = g w * g w' := by
        simp only [g, add_smul]
        exact expUnit_add_of_commute (((Commute.refl Y).smul_left w).smul_right w')
      simp only [ψ, ← map_mul]
      congr 1
      exact Subtype.ext hgw
    have hzero : ψ 0 = 1 := by simpa using hadd 0 0
    have hconj : ∀ w, ψ (μ * w) = ψ w := by
      intro w
      have h1 : g (μ * w) = t * g w * t⁻¹ := by
        simp only [g]
        rw [← expUnit_conj]
        congr 1
        rw [mul_comm, mul_smul, ← hYμ, ← map_smul]
        rfl
      have htH := hTH ht
      have h2 : (⟨g (μ * w), hg _⟩ : H) = ⟨t, htH⟩ * ⟨g w, hg w⟩ * ⟨t, htH⟩⁻¹ :=
        Subtype.ext h1
      simp only [ψ, h2, map_mul, map_inv]
      rw [mul_comm (φ ⟨t, htH⟩), mul_assoc, mul_inv_cancel, mul_one]
    have hall : ∀ w, ψ w = 1 := by
      intro w
      have hμ' : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
      set v := w / (μ - 1)
      have hw : w = μ * v + -v := by
        simp only [v]
        field_simp
        ring
      rw [hw, hadd, hconj, ← hadd, add_neg_cancel, hzero]
    have hs : expUnit Mat (s • Y) = g (s : ℂ) := by simp only [g, Complex.coe_smul]
    rw [hs]
    exact hmemK _ (hg _) (hall _)
  -- induction on the dimension of an `Ad T`-stable complex subspace of the Lie algebra
  have main : ∀ (m : ℕ) (V : Submodule ℂ Mat), Module.finrank ℂ V = m →
      (∀ X ∈ V, X ∈ lieAlgebra H hH) → (∀ t ∈ T, ∀ X ∈ V, conjLinear t X ∈ V) → ∀ X ∈ V, X ∈ N := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro V hVm hVH hVT
    by_cases hfix : ∀ t ∈ T, ∀ X ∈ V, conjLinear t X = X
    · intro X hX s
      have hmem : expUnit Mat (s • X) ∈ H := mem_lieAlgebra_iff.mp (hVH X hX) s
      refine hmemK _ hmem (hcent _ hmem fun t ht => ?_)
      have h1 : t * expUnit Mat (s • X) * t⁻¹ = expUnit Mat (s • X) := by
        rw [← expUnit_conj]
        congr 1
        rw [mul_smul_comm, smul_mul_assoc, ← conjC_apply, hfix t ht X hX]
      exact (mul_inv_eq_iff_eq_mul.mp h1).symm
    · push Not at hfix
      obtain ⟨t, ht, X₀, hX₀, hne⟩ := hfix
      obtain ⟨d, hd⟩ := hp t ht
      have htop := iSup_eigenspace_conjC_eq_top t p d hd
      have hVinv : ∀ X ∈ V, conjLinear t X ∈ V := hVT t ht
      have hdecomp : ∀ X ∈ V, X ∈ ⨆ μ, V ⊓ Module.End.eigenspace (conjLinear t) μ := by
        intro X hX
        have h := Submodule.inf_iSup_genEigenspace (f := conjLinear t) (p := V) hVinv 1
        have hX' : X ∈ V ⊓ ⨆ μ, Module.End.genEigenspace (conjLinear t) μ 1 := by
          refine ⟨hX, ?_⟩
          change X ∈ ⨆ μ, Module.End.eigenspace (conjLinear t) μ
          rw [htop]
          trivial
        rw [h] at hX'
        exact hX'
      intro X hX
      refine Submodule.iSup_induction _ (motive := fun Y => Y ∈ N) (hdecomp X hX) ?_ N.zero_mem
        (fun _ _ => N.add_mem)
      rintro μ Y ⟨hYV, hYμ⟩
      have hYμ' : conjLinear t Y = μ • Y := Module.End.mem_eigenspace_iff.mp hYμ
      by_cases hμ : μ = 1
      · subst hμ
        let W : Submodule ℂ Mat := V ⊓ Module.End.eigenspace (conjLinear t) 1
        have hWV : W < V := by
          refine lt_of_le_of_ne inf_le_left fun h => hne ?_
          have : X₀ ∈ W := h ▸ hX₀
          have h3 := Module.End.mem_eigenspace_iff.mp this.2
          rwa [one_smul] at h3
        have hWm : Module.finrank ℂ W < m := hVm ▸ Submodule.finrank_lt_finrank_of_lt hWV
        refine ih _ hWm W rfl (fun Z hZ => hVH Z hZ.1) (fun u hu Z hZ => ⟨hVT u hu Z hZ.1, ?_⟩)
          Y ⟨hYV, hYμ⟩
        have hZ1 : conjLinear t Z = Z := by
          have h3 := Module.End.mem_eigenspace_iff.mp hZ.2
          rwa [one_smul] at h3
        refine Module.End.mem_eigenspace_iff.mpr ?_
        rw [one_smul, ← conjC_mul, (hTcomm t ht u hu).eq, conjC_mul, hZ1]
      · exact heig t ht μ hμ Y (hVH Y hYV) hYμ'
  have key : ∀ X ∈ lieAlgebra H hH, X ∈ N := by
    refine main _ (lieAlgebra H hH).toSubmodule rfl (fun X hX => hX) ?_
    intro t ht X hX
    exact conj_mem_lieAlgebra (g := t)
      (fun y hy => H.mul_mem (H.mul_mem (hTH ht) hy) (H.inv_mem (hTH ht))) hX
  have hle : H ≤ K := le_of_forall_expUnit_mem hconn fun X hX =>
    expUnit_mem_of_mem_lieSubmodule hKc (key X hX)
  refine MonoidHom.ext fun x => ?_
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have hyx' : y = x := Subtype.ext hyx
  subst hyx'
  simpa using hy

end Langlands.Group.MatrixGroupCharacter
