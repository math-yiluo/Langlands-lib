import Langlands.Global.HermitianFrameLattice

/-! # The trace character and Hermitian frequencies on adelic triples -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open Langlands.Shimura Langlands.Algebra Langlands.Automorphic.CuspidalWhittaker
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

local notation "Af" => FiniteAdeles ℚ

theorem splitCharacter_add (x y : ℝ) (u v : Af) :
    splitCharacter (x + y) (u + v) = splitCharacter x u * splitCharacter y v := by
  have h : adelicCharacter ℚ (0, u + v) = adelicCharacter ℚ (0, u) * adelicCharacter ℚ (0, v) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    apply adeles_ext <;> simp
  rw [splitCharacter, unitExp_add, h, splitCharacter, splitCharacter]
  ac_rfl

theorem splitCharacter_neg (x : ℝ) (u : Af) :
    splitCharacter (-x) (-u) = (splitCharacter x u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← splitCharacter_add, add_neg_cancel, add_neg_cancel]
  simpa using splitCharacter_diagonal 0

theorem splitCharacter_real (x : ℝ) : splitCharacter x 0 = unitExp x := by
  have he : adelicCharacter ℚ (0, 0) = 1 := (adelicCharacter ℚ).map_zero_eq_one
  rw [splitCharacter, he, mul_one]

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "V" => (B × B × B)
local notation "X" => (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B)
local notation "Xf" => (Af ⊗[ℚ] B × Af ⊗[ℚ] B × Af ⊗[ℚ] B)
local notation "Z" => (X × Xf)

/-- The Fourier pairing of adelic triples. -/
def adelicFramePairing (x y : Z) : Circle :=
  splitCharacter (frameTracePolar (σ.baseChange ℝ) (realLevel σ a) x.1 y.1)
    (frameTracePolar (σ.baseChange Af) (finiteLevel σ a) x.2 y.2)

/-- A nondegenerate rational Hermitian frequency evaluated on an adelic triple. -/
def adelicFramePhase (t : symmetricFrequency σ) (x : Z) : Circle :=
  splitCharacter (frameTraceValue (σ.baseChange ℝ) (realLevel σ a) (1 ⊗ₜ[ℚ] t.val.val) x.1)
    (frameTraceValue (σ.baseChange Af) (finiteLevel σ a) (1 ⊗ₜ[ℚ] t.val.val) x.2)

theorem adelicFramePairing_add_left (x y z : Z) :
    adelicFramePairing σ a (x + y) z = adelicFramePairing σ a x z * adelicFramePairing σ a y z := by
  simp only [adelicFramePairing, Prod.fst_add, Prod.snd_add, frameTracePolar_add_left,
    splitCharacter_add]

theorem adelicFramePairing_add_right (x y z : Z) :
    adelicFramePairing σ a x (y + z) = adelicFramePairing σ a x y * adelicFramePairing σ a x z := by
  simp only [adelicFramePairing, Prod.fst_add, Prod.snd_add, frameTracePolar_add_right,
    splitCharacter_add]

private theorem extension_fixed (R : Type) [CommRing R] [Algebra ℚ R] (t : symmetricFrequency σ) :
    σ.baseChange R (1 ⊗ₜ[ℚ] t.val.val) = 1 ⊗ₜ[ℚ] t.val.val := by
  rw [AlgebraInvolution.baseChange_tmul, t.property]

theorem adelicFramePhase_add (t : symmetricFrequency σ) (x y : Z) :
    adelicFramePhase σ a t (x + y) = adelicFramePhase σ a t x * adelicFramePhase σ a t y *
      adelicFramePairing σ a x (adelicFrameRight t.val y) := by
  simp only [adelicFramePhase, Prod.fst_add, Prod.snd_add, frameTraceValue_add _ _ (extension_fixed σ ℝ t),
    frameTraceValue_add _ _ (extension_fixed σ Af t), splitCharacter_add]
  rfl

private theorem value_inversion (R : Type) [CommRing R] [Algebra ℚ R] (t : symmetricFrequency σ)
    (x : R ⊗[ℚ] B × R ⊗[ℚ] B × R ⊗[ℚ] B) :
    frameTraceValue (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B)) (1 ⊗ₜ[ℚ] (frequencyInversion σ t).val.val)
      (extendedFrameRight R t.val x) =
      -frameTraceValue (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B)) (1 ⊗ₜ[ℚ] t.val.val) x := by
  rw [frequencyInversion_val, Units.val_neg, TensorProduct.tmul_neg]
  let u := Units.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] R ⊗[ℚ] B).toMonoidHom t.val
  exact frameTraceValue_neg_inv (σ.baseChange R) _ u (extension_fixed σ R t) x

theorem adelicFramePhase_inversion (t : symmetricFrequency σ) (x : Z) :
    adelicFramePhase σ a (frequencyInversion σ t) (adelicFrameRight t.val x) =
      (adelicFramePhase σ a t x)⁻¹ := by
  unfold adelicFramePhase realLevel finiteLevel
  rw [← splitCharacter_neg]
  exact congrArg₂ splitCharacter (value_inversion σ a ℝ t x.1) (value_inversion σ a Af t x.2)

variable [Module.Finite ℚ B]

theorem adelicFramePairing_lattice (γ δ : frameLattice B) : adelicFramePairing σ a γ δ = 1 := by
  obtain ⟨x, rfl⟩ := frameLatticeEquiv.surjective γ
  obtain ⟨y, rfl⟩ := frameLatticeEquiv.surjective δ
  simp only [frameLatticeEquiv_apply, adelicFramePairing, frameDiagonal, AddMonoidHom.prod_apply,
    realLevel, finiteLevel, frameTracePolar_extension]
  exact splitCharacter_diagonal _

theorem adelicFramePhase_lattice (t : symmetricFrequency σ) (γ : frameLattice B) :
    adelicFramePhase σ a t γ = 1 := by
  obtain ⟨x, rfl⟩ := frameLatticeEquiv.surjective γ
  simp only [frameLatticeEquiv_apply, adelicFramePhase, frameDiagonal, AddMonoidHom.prod_apply,
    realLevel, finiteLevel, frameTraceValue_extension]
  exact splitCharacter_diagonal _

theorem adelicFramePairing_real (x y : V) :
    adelicFramePairing σ a (frameDiagonal x) (frameExtension ℝ y, 0) =
      unitExp ((frameTracePolar σ (a : B) x y : ℚ) : ℝ) := by
  have hz : frameTracePolar (σ.baseChange Af) (finiteLevel σ a) (frameExtension Af x) 0 = 0 := by
    simp [frameTracePolar, framePair]
  simp only [adelicFramePairing, frameDiagonal, AddMonoidHom.prod_apply, realLevel,
    frameTracePolar_extension, hz]
  exact splitCharacter_real _

/-- Every nonzero lattice vector admits a real test vector with nontrivial character. -/
theorem adelicFramePairing_separating [IsSimpleRing B] (ha : IsUnit (a : B))
    (γ : frameLattice B) (hγ : γ ≠ 0) : ∃ y, adelicFramePairing σ a γ y ≠ 1 := by
  obtain ⟨x, rfl⟩ := frameLatticeEquiv.surjective γ
  have hσ : σ (a : B) = a := sub_eq_zero.mp a.property
  have hn : ¬ ∀ y, frameTracePolar σ (a : B) x y = 0 := by
    intro h
    exact hγ (by rw [frameTracePolar_separating σ a hσ ha x h, map_zero])
  obtain ⟨y, hy⟩ := not_forall.mp hn
  let r := frameTracePolar σ (a : B) x y
  have hscale (c : ℚ) : frameTracePolar σ (a : B) x (c • y) = c * r := by
    unfold r
    rw [frameTracePolar_eq_two_mul σ a hσ, frameTracePolar_eq_two_mul σ a hσ]
    have he : c • y = (c • y.1, c • y.2.1, c • y.2.2) := rfl
    rw [he]
    simp only [framePair, mul_smul_comm, ← smul_add,
      map_smul, smul_eq_mul]
    ring
  refine ⟨(frameExtension ℝ (((1 / 2 : ℚ) / r) • y), 0), ?_⟩
  rw [frameLatticeEquiv_apply, adelicFramePairing_real, hscale, div_mul_cancel₀ _ hy,
    Ne, unitExp_eq_one_iff]
  rintro ⟨m, hm⟩
  norm_num at hm
  have h₀ : (0 : ℝ) < m := by linarith
  have h₁ : (m : ℝ) < 1 := by linarith
  have : 0 < m := by exact_mod_cast h₀
  have : m < 1 := by exact_mod_cast h₁
  omega

end Langlands.Global.WeilSiegel
