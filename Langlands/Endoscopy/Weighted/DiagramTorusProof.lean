import Langlands.Endoscopy.Weighted.DiagramTorus
import Mathlib.Algebra.Module.Projective

/-! # The fixed torus and the quotient torus: proof of the lattice calculation

`diagramTorus` proves `DiagramTorusStatement`. The norm `N = ∑ i < n, s ^ i` has
`s`-fixed image and kills the saturation of `(1 - s) L`. Through a section of the
surjection `π` it factors as `N = N' ∘ π`, and `π ∘ N' = n`. After base change,
`n⁻¹ N'_k` is an inverse. Every inverse `j` satisfies `j (π_k x) = x` on
`s_k`-fixed vectors, because `N_k = N'_k ∘ π_k` is multiplication by `n` there. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard
open scoped TensorProduct

universe u

variable {D D' : BasedDatum.{0,0,0}} {θ : D.datum.Aut} {n : ℕ} {π : D.Y →+ D'.Y}

/-- The norm `∑ i < n, s ^ i` as a `ℤ`-linear endomorphism of the cocharacter lattice. -/
private def normEnd (θ : D.datum.Aut) (n : ℕ) : Module.End ℤ D.Y :=
  ∑ i ∈ Finset.range n, (diagramTwist (D := D) θ).toLinearMap ^ i

/-- Powers in `Module.End` and in the automorphism group agree. -/
private lemma twistEnd_pow_apply (i : ℕ) (x : D.Y) :
    ((diagramTwist (D := D) θ).toLinearMap ^ i) x = (diagramTwist (D := D) θ ^ i) x := by
  rw [Module.End.pow_apply, LinearEquiv.pow_apply]
  rfl

/-- `normEnd` is `diagramNorm`. -/
private lemma normEnd_apply (x : D.Y) : normEnd θ n x = diagramNorm θ n x := by
  simp only [normEnd, diagramNorm, LinearMap.sum_apply, twistEnd_pow_apply]

private lemma twist_pow_succ (i : ℕ) (x : D.Y) :
    (diagramTwist (D := D) θ ^ (i + 1)) x =
      diagramTwist (D := D) θ ((diagramTwist (D := D) θ ^ i) x) := by
  rw [pow_succ', LinearEquiv.mul_apply]

private lemma twist_pow_succ' (i : ℕ) (x : D.Y) :
    (diagramTwist (D := D) θ ^ (i + 1)) x =
      (diagramTwist (D := D) θ ^ i) (diagramTwist (D := D) θ x) := by
  rw [pow_succ, LinearEquiv.mul_apply]

/-- The image of the norm is fixed, by telescoping with `s ^ n = 1`. -/
private lemma twist_diagramNorm (h : diagramTwist (D := D) θ ^ n = 1) (x : D.Y) :
    diagramTwist (D := D) θ (diagramNorm θ n x) = diagramNorm θ n x := by
  unfold diagramNorm
  rw [map_sum]
  simp_rw [← twist_pow_succ]
  have hn : (diagramTwist (D := D) θ ^ n) x = (diagramTwist (D := D) θ ^ 0) x := by
    rw [h, pow_zero]
  have key := (Finset.sum_range_succ (fun i => (diagramTwist (D := D) θ ^ i) x) n).symm.trans
    (Finset.sum_range_succ' (fun i => (diagramTwist (D := D) θ ^ i) x) n)
  rw [hn] at key
  exact (add_right_cancel key).symm

/-- The norm commutes with `s`. -/
private lemma diagramNorm_twist (x : D.Y) :
    diagramNorm θ n (diagramTwist (D := D) θ x) =
      diagramTwist (D := D) θ (diagramNorm θ n x) := by
  unfold diagramNorm
  rw [map_sum]
  simp_rw [← twist_pow_succ, twist_pow_succ']

/-- The norm kills `(1 - s) L`. -/
private lemma diagramNorm_sub_twist (h : diagramTwist (D := D) θ ^ n = 1) (y : D.Y) :
    diagramNorm θ n (y - diagramTwist (D := D) θ y) = 0 := by
  rw [← normEnd_apply, map_sub, normEnd_apply, normEnd_apply, diagramNorm_twist,
    twist_diagramNorm h, sub_self]

/-- The cocharacter lattice is torsion free. -/
private lemma eq_zero_of_nsmul {m : ℕ} (hm : 0 < m) {z : D.Y} (hz : m • z = 0) : z = 0 := by
  rw [← natCast_zsmul] at hz
  exact (smul_eq_zero_iff_right (by exact_mod_cast hm.ne')).1 hz

/-- On fixed vectors the norm is multiplication by `n`. -/
private lemma diagramNorm_of_fixed {x : D.Y} (hx : diagramTwist (D := D) θ x = x) :
    diagramNorm θ n x = n • x := by
  have hpow : ∀ i : ℕ, (diagramTwist (D := D) θ ^ i) x = x := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [twist_pow_succ, ih, hx]
  simp [diagramNorm, hpow]

namespace DiagramTorusQuotient

variable (hq : DiagramTorusQuotient D D' θ n π)
include hq

/-- `π` is `s`-invariant: take `m = 1` in the kernel condition. -/
private lemma map_twist (y : D.Y) : π (diagramTwist (D := D) θ y) = π y := by
  have h := (hq.kernel (y - diagramTwist (D := D) θ y)).2 ⟨1, one_pos, y, one_smul _ _⟩
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

private lemma map_twist_pow (i : ℕ) (y : D.Y) : π ((diagramTwist (D := D) θ ^ i) y) = π y := by
  induction i with
  | zero => rfl
  | succ i ih => rw [twist_pow_succ, hq.map_twist, ih]

/-- `π (N x) = n π x`. -/
private lemma map_diagramNorm (x : D.Y) : π (diagramNorm θ n x) = n • π x := by
  simp [diagramNorm, map_sum, hq.map_twist_pow]

/-- The norm kills the kernel of `π`, the saturation of `(1 - s) L`. -/
private lemma diagramNorm_of_ker {x : D.Y} (hx : π x = 0) : diagramNorm θ n x = 0 := by
  obtain ⟨m, hm, y, hy⟩ := (hq.kernel x).1 hx
  apply eq_zero_of_nsmul hm
  rw [← normEnd_apply, ← map_nsmul, normEnd_apply, hy, diagramNorm_sub_twist hq.period]

/-- The norm descends along the surjection `π`. -/
private lemma exists_descent : ∃ N' : D'.Y →ₗ[ℤ] D.Y,
    N' ∘ₗ π.toIntLinearMap = normEnd θ n := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π.toIntLinearMap LinearMap.id
    (by exact hq.onto)
  refine ⟨normEnd θ n ∘ₗ σ, LinearMap.ext fun x => ?_⟩
  have hσx : π (σ (π x)) = π x := LinearMap.congr_fun hσ (π x)
  have h0 : π (σ (π x) - x) = 0 := by rw [map_sub, hσx, sub_self]
  have := hq.diagramNorm_of_ker h0
  rw [← normEnd_apply, map_sub, sub_eq_zero] at this
  simpa using this

end DiagramTorusQuotient

/-- After base change, the norm is the sum of the powers of `s_k`. -/
private lemma normEnd_baseChange (k : Type u) [CommRing k] :
    (normEnd θ n).baseChange k =
      ∑ i ∈ Finset.range n, ((diagramTwist (D := D) θ).toLinearMap.baseChange k) ^ i := by
  have h := map_sum (LinearMap.baseChangeHom ℤ k D.Y D.Y)
    (fun i => (diagramTwist (D := D) θ).toLinearMap ^ i) (Finset.range n)
  simp only [LinearMap.baseChangeHom_apply] at h
  rw [normEnd, h]
  simp_rw [LinearMap.baseChange_pow]

/-- On `s_k`-fixed vectors the base-changed norm is multiplication by `n`. -/
private lemma normEnd_baseChange_of_fixed (k : Type u) [CommRing k] {x : k ⊗[ℤ] D.Y}
    (hx : (diagramTwist (D := D) θ).toLinearMap.baseChange k x = x) :
    (normEnd θ n).baseChange k x = (n : k) • x := by
  have hpow : ∀ i : ℕ, (((diagramTwist (D := D) θ).toLinearMap.baseChange k) ^ i) x = x := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, hx]
  rw [normEnd_baseChange, LinearMap.sum_apply, Finset.sum_congr rfl (fun i _ => hpow i),
    Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

/-- Waldspurger's fixed-to-quotient torus calculation (*À propos du lemme fondamental
pondéré tordu*, §5.3): `π` is injective on `s`-fixed cocharacters with image containing
`n L'`, and after inverting `n` its inverse is unique and computed by averaging a lift. -/
theorem diagramTorus : DiagramTorusStatement.{u} := by
  intro D D' θ n π hq
  obtain ⟨N', hN'⟩ := hq.exists_descent
  have hN'π : ∀ x, N' (π x) = diagramNorm θ n x := fun x => by
    rw [← normEnd_apply, ← hN']
    rfl
  have hsN' : (diagramTwist (D := D) θ).toLinearMap ∘ₗ N' = N' := by
    refine LinearMap.ext fun y' => ?_
    obtain ⟨x, rfl⟩ := hq.onto y'
    rw [LinearMap.comp_apply, hN'π, LinearEquiv.coe_coe, twist_diagramNorm hq.period]
  have hπN' : π.toIntLinearMap ∘ₗ N' = (n : ℤ) • LinearMap.id := by
    refine LinearMap.ext fun y' => ?_
    obtain ⟨x, rfl⟩ := hq.onto y'
    rw [LinearMap.comp_apply, hN'π, AddMonoidHom.coe_toIntLinearMap, hq.map_diagramNorm,
      LinearMap.smul_apply, LinearMap.id_apply, natCast_zsmul]
  refine ⟨?_, ?_, fun k _ hk => ?_⟩
  · intro x hx x' hx' hxx'
    have hx : diagramTwist (D := D) θ x = x := hx
    have hx' : diagramTwist (D := D) θ x' = x' := hx'
    have hz : π (x - x') = 0 := by rw [map_sub, hxx', sub_self]
    have hfix : diagramTwist (D := D) θ (x - x') = x - x' := by
      rw [map_sub, hx, hx']
    have h1 := hq.diagramNorm_of_ker hz
    rw [diagramNorm_of_fixed hfix] at h1
    exact sub_eq_zero.1 (eq_zero_of_nsmul hq.positive h1)
  · intro y'
    obtain ⟨x, rfl⟩ := hq.onto y'
    exact ⟨diagramNorm θ n x, twist_diagramNorm hq.period x, hq.map_diagramNorm x⟩
  · have hNk : ∀ x, N'.baseChange k (π.toIntLinearMap.baseChange k x) =
        (normEnd θ n).baseChange k x := by
      intro x
      rw [← hN', LinearMap.baseChange_comp, LinearMap.comp_apply]
    -- Any inverse is the identity after `π_k` on `s_k`-fixed vectors.
    have hinv : ∀ j, IsDiagramInverse (D := D) (D' := D') k θ π j →
        ∀ x, (diagramTwist (D := D) θ).toLinearMap.baseChange k x = x →
          j (π.toIntLinearMap.baseChange k x) = x := by
      intro j hj x hx
      obtain ⟨hs, hπ⟩ := hj
      have hz1 : (diagramTwist (D := D) θ).toLinearMap.baseChange k
          (j (π.toIntLinearMap.baseChange k x) - x) = j (π.toIntLinearMap.baseChange k x) - x := by
        rw [map_sub, hs, hx]
      have hz2 : π.toIntLinearMap.baseChange k (j (π.toIntLinearMap.baseChange k x) - x) = 0 := by
        rw [map_sub, hπ, sub_self]
      have h := normEnd_baseChange_of_fixed (n := n) k hz1
      rw [← hNk, hz2, map_zero] at h
      rw [← sub_eq_zero]
      exact hk.smul_eq_zero.1 h.symm
    -- The averaged lift is an inverse.
    have hj₀ : IsDiagramInverse (D := D) (D' := D') k θ π
        (((hk.unit⁻¹ : kˣ) : k) • N'.baseChange k) := by
      constructor
      · intro y
        rw [LinearMap.smul_apply, map_smul, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
          hsN']
      · intro y
        rw [LinearMap.smul_apply, map_smul, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
          hπN', LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply,
          LinearMap.id_apply, ← Int.cast_smul_eq_zsmul k, smul_smul, Int.cast_natCast,
          hk.val_inv_mul, one_smul]
    refine ⟨⟨_, hj₀, fun j hj => LinearMap.ext fun y => ?_⟩, fun j hj => ⟨fun x => ?_, hinv j hj⟩⟩
    · calc j y = j (π.toIntLinearMap.baseChange k
            ((((hk.unit⁻¹ : kˣ) : k) • N'.baseChange k) y)) := by rw [hj₀.2 y]
        _ = _ := hinv j hj _ (hj₀.1 y)
    · have hfix : (diagramTwist (D := D) θ).toLinearMap.baseChange k
          ((1 : k) ⊗ₜ[ℤ] diagramNorm θ n x) = (1 : k) ⊗ₜ[ℤ] diagramNorm θ n x := by
        rw [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, twist_diagramNorm hq.period]
      have h := hinv j hj _ hfix
      rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, hq.map_diagramNorm] at h
      rw [← h, ← map_smul, Nat.cast_smul_eq_nsmul]
      congr 1
      exact (map_nsmul (TensorProduct.mk ℤ k D'.Y (1 : k)) n (π x)).symm

end Langlands.Endoscopy.Weighted
