import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.NormalizedIntertwining.Archimedean.DeterminantTwist
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningHeightBound

/-!
# Determinant twists of archimedean blocks

A real determinant twist sends a block of functions to another block.
The determinant character has moderate growth in the unit height.
The compact-finite actions are identified up to a scalar shift of the
Lie action, preserving irreducibility and admissibility.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis LeviTensor

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {n : ℕ}

private theorem detCharacter_one (s : ℝ) :
    detCharacter F n (s : ℂ) 1 = 1 :=
  detCharacter_eq_one (s : ℂ) (one_mem _)

private theorem norm_detCharacter_le_height_of_nonneg (s : ℝ) (hs : 0 ≤ s)
    (g : Langlands.GeneralLinear n F) :
    ‖detCharacter F n (s : ℂ) g‖ ≤ ((n.factorial : ℝ) ^ Module.finrank ℝ F) ^ s *
      unitHeight g ^ ((n * Module.finrank ℝ F) * ⌈s⌉₊) := by
  let d := Module.finrank ℝ F
  have hg (i j : Fin n) : ‖g.val i j‖ ≤ unitHeight g :=
    (HeightBound.norm_apply_le_norm g.val i j).trans (norm_val_le_unitHeight g)
  have hd := pow_le_pow_left₀ (norm_nonneg g.val.det) (HeightBound.norm_det_le hg) d
  rw [mul_pow, ← pow_mul] at hd
  have hχ : ‖detCharacter F n (s : ℂ) g‖ = (‖g.val.det‖ ^ d) ^ s := by
    rw [detCharacter, Complex.norm_cpow_real, normalizedDeterminantAbs_apply,
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have h₁ : 1 ≤ unitHeight g ^ (n * d) := one_le_pow₀ (one_le_unitHeight g)
  have hC : 0 ≤ ((n.factorial : ℝ) ^ d) ^ s := Real.rpow_nonneg (by positivity) _
  calc
    ‖detCharacter F n (s : ℂ) g‖ = (‖g.val.det‖ ^ d) ^ s := hχ
    _ ≤ (((n.factorial : ℝ) ^ d) * unitHeight g ^ (n * d)) ^ s :=
      Real.rpow_le_rpow (by positivity) hd hs
    _ = ((n.factorial : ℝ) ^ d) ^ s * (unitHeight g ^ (n * d)) ^ s :=
      Real.mul_rpow (by positivity) (zero_le_one.trans h₁)
    _ ≤ ((n.factorial : ℝ) ^ d) ^ s * (unitHeight g ^ (n * d)) ^ (⌈s⌉₊ : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁ (Nat.le_ceil s)) hC
    _ = _ := by rw [Real.rpow_natCast, ← pow_mul]

private theorem norm_detCharacter_le_height (s : ℝ) (g : Langlands.GeneralLinear n F) :
    ‖detCharacter F n (s : ℂ) g‖ ≤ ((n.factorial : ℝ) ^ Module.finrank ℝ F) ^ |s| *
      unitHeight g ^ ((n * Module.finrank ℝ F) * ⌈|s|⌉₊) := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact norm_detCharacter_le_height_of_nonneg s hs g
  · rw [abs_of_neg hs]
    have hmul := detCharacter_mul n (s : ℂ) g g⁻¹
    rw [mul_inv_cancel, detCharacter_one] at hmul
    have he : detCharacter F n ((-s : ℝ) : ℂ) g⁻¹ = detCharacter F n (s : ℂ) g := by
      rw [Complex.ofReal_neg, detCharacter_neg,
        eq_inv_of_mul_eq_one_right hmul.symm, inv_inv]
    rw [← he]
    simpa only [unitHeight_inv] using norm_detCharacter_le_height_of_nonneg (-s)
      (neg_nonneg.mpr hs.le) g⁻¹

/-- Multiply every function of a block by the real determinant character. -/
def blockDeterminantTwist (J : Block F n) (s : ℝ) : Block F n where
  space := J.space.map (determinantTwist s).toLinearMap
  smooth := by
    rintro _ ⟨f, hf, rfl⟩
    exact determinantTwist_smooth s (J.smooth f hf)
  translate := by
    rintro g _ ⟨f, hf, rfl⟩
    change Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g
      (determinantTwist s f) ∈ _
    rw [determinantTwist_rightTranslation]
    exact Submodule.smul_mem _ _ ⟨_, J.translate g f hf, rfl⟩
  derivative := by
    rintro X _ ⟨f, hf, rfl⟩
    change rightDerivative (matrixModel F n) X (determinantTwist s f) ∈ _
    rw [determinantTwist_rightDerivative s X (J.smooth f hf)]
    exact ⟨_, J.space.add_mem (J.derivative X f hf) (J.space.smul_mem _ hf), rfl⟩
  moderateGrowth := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨C, k, hk⟩ := J.moderateGrowth f hf
    let c := ((n.factorial : ℝ) ^ Module.finrank ℝ F) ^ |s|
    let l := (n * Module.finrank ℝ F) * ⌈|s|⌉₊
    refine ⟨c * C, l + k, fun g => ?_⟩
    have hbound : 0 ≤ c * unitHeight g ^ l :=
      (norm_nonneg _).trans (norm_detCharacter_le_height s g)
    change ‖detCharacter F n (s : ℂ) g * f g‖ ≤ _
    rw [norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (norm_detCharacter_le_height s g) (hk g) (norm_nonneg _) hbound

/-- The compact-finite parts of a block and its determinant twist. -/
def blockDeterminantTwistKFinite (J : Block F n) (s : ℝ) :
    J.KFinite ≃ₗ[ℂ] (blockDeterminantTwist J s).KFinite :=
  determinantTwistKFinite s rfl

theorem blockDeterminantTwistKFinite_rep (J : Block F n) (s : ℝ)
    (k : Matrix.unitaryGroup (Fin n) F) (v : J.KFinite) :
    (blockDeterminantTwist J s).gkRep k (blockDeterminantTwistKFinite J s v) =
      blockDeterminantTwistKFinite J s (J.gkRep k v) :=
  determinantTwistKFinite_rep rfl (fun g _ => J.translate g)
    (fun g _ => (blockDeterminantTwist J s).translate g) k v

theorem blockDeterminantTwistKFinite_lie (J : Block F n) (s : ℝ)
    (X : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F) (v : J.KFinite) :
    (blockDeterminantTwist J s).gkLie X (blockDeterminantTwistKFinite J s v) =
      blockDeterminantTwistKFinite J s (J.gkLie X v) +
        determinantTwistDifferential F n s X • blockDeterminantTwistKFinite J s v :=
  determinantTwistKFinite_lie rfl (fun g _ => J.translate g)
    (fun g _ => (blockDeterminantTwist J s).translate g)
    J.smooth (blockDeterminantTwist J s).smooth J.derivative (blockDeterminantTwist J s).derivative X v

theorem blockDeterminantTwist_irreducibleAdmissible (J : Block F n) (s : ℝ)
    (hJ : J.IsIrreducibleAdmissible) : (blockDeterminantTwist J s).IsIrreducibleAdmissible := by
  let e := blockDeterminantTwistKFinite J s
  have hK := blockDeterminantTwistKFinite_rep J s
  have hX := blockDeterminantTwistKFinite_lie J s
  refine ⟨⟨e.toEquiv.nontrivial_congr.mp hJ.1.1, ?_⟩, ?_⟩
  · intro U hUK hUX
    let V := U.comap e.toLinearMap
    have hVK (k : Matrix.unitaryGroup (Fin n) F) (v : J.KFinite) (hv : v ∈ V) :
        J.gkRep k v ∈ V := by
      change e (J.gkRep k v) ∈ U
      rw [← hK k v]
      exact hUK k _ hv
    have hVX (X : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F) (v : J.KFinite) (hv : v ∈ V) :
        J.gkLie X v ∈ V := by
      change e v ∈ U at hv
      have h := U.sub_mem (hUX X (e v) hv)
        (U.smul_mem (determinantTwistDifferential F n s X) hv)
      rw [hX X v, add_sub_cancel_right] at h
      exact h
    have hmap : V.map e.toLinearMap = U :=
      Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr e.surjective]; exact le_top)
    rcases hJ.1.2 V hVK hVX with h | h
    · rw [h, Submodule.map_bot] at hmap
      exact Or.inl hmap.symm
    · rw [h, ← LinearMap.range_eq_map, LinearMap.range_eq_top.mpr e.surjective] at hmap
      exact Or.inr hmap.symm
  · let A : (blockDeterminantTwist J s).gkRep.IntertwiningMap J.gkRep :=
      ⟨e.symm.toLinearMap, fun k => LinearMap.ext fun w => by
        obtain ⟨v, rfl⟩ := e.surjective w
        change e.symm ((blockDeterminantTwist J s).gkRep k (e v)) = J.gkRep k (e.symm (e v))
        rw [hK k v, e.symm_apply_apply, e.symm_apply_apply]⟩
    exact hJ.2.of_injective A e.symm.injective

end Langlands.NormalizedIntertwining.Archimedean
