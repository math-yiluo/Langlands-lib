import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.EllipticCartanStructure

/-!
# Root characters on exponentials

For `Y ∈ 𝔤` and an eigenvector `X ∈ 𝔤_ℂ` of `ad(1 ⊗ Y)` with eigenvalue `c`, the complexified
adjoint action of `exp Y` multiplies `X` by `e^c` (`complexAdjoint_exp_of_lie_eq_smul`). The proof
writes `X = 1 ⊗ A + i ⊗ B` with `A, B ∈ 𝔤` (`complexRe`, `complexIm`): then
`ad(Y)^n A = Re(c^n) A − Im(c^n) B` and `ad(Y)^n B = Im(c^n) A + Re(c^n) B`, and summing the
exponential series of `ad(Y)` gives `Ad(exp Y) A = Re(e^c) A − Im(e^c) B`, and likewise for `B`.

Consequently, if the root space of `α` is one-dimensional, the root character is
`ξ_α(exp Y) = e^{α(Y)}` for `Y ∈ 𝔥 ∩ ⁰𝔤` (`cartanRootCharacter_cartanZeroExp_of_finrank_one`).
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Real and imaginary parts in `𝔤_ℂ = ℂ ⊗_ℝ 𝔤` -/

variable (R) in
/-- The real part `𝔤_ℂ → 𝔤`, `z ⊗ A ↦ Re(z) A`. -/
def complexRe : R.complexLieAlgebra →ₗ[ℝ] R.lieAlgebra :=
  TensorProduct.lift ((LinearMap.lsmul ℝ R.lieAlgebra).comp Complex.reLm)

variable (R) in
/-- The imaginary part `𝔤_ℂ → 𝔤`, `z ⊗ A ↦ Im(z) A`. -/
def complexIm : R.complexLieAlgebra →ₗ[ℝ] R.lieAlgebra :=
  TensorProduct.lift ((LinearMap.lsmul ℝ R.lieAlgebra).comp Complex.imLm)

@[simp] theorem complexRe_tmul (z : ℂ) (A : R.lieAlgebra) :
    R.complexRe (z ⊗ₜ[ℝ] A) = z.re • A := by
  simp [complexRe]

@[simp] theorem complexIm_tmul (z : ℂ) (A : R.lieAlgebra) :
    R.complexIm (z ⊗ₜ[ℝ] A) = z.im • A := by
  simp [complexIm]

/-- `X = 1 ⊗ Re X + i ⊗ Im X`. -/
theorem eq_one_tmul_complexRe_add (X : R.complexLieAlgebra) :
    X = (1 : ℂ) ⊗ₜ[ℝ] R.complexRe X + Complex.I ⊗ₜ[ℝ] R.complexIm X := by
  induction X using TensorProduct.inductionOn with
  | tmul z A =>
    rw [complexRe_tmul, complexIm_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.add_tmul]
    congr 1
    simp only [Complex.real_smul, mul_one]
    exact (Complex.re_add_im z).symm
  | add X₁ X₂ h₁ h₂ =>
    conv_lhs => rw [h₁, h₂]
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel

theorem complexRe_smul (w : ℂ) (X : R.complexLieAlgebra) :
    R.complexRe (w • X) = w.re • R.complexRe X - w.im • R.complexIm X := by
  induction X using TensorProduct.inductionOn with
  | tmul z A =>
    rw [TensorProduct.smul_tmul', complexRe_tmul, complexRe_tmul, complexIm_tmul, smul_eq_mul,
      Complex.mul_re, sub_smul, mul_smul, mul_smul]
  | add X₁ X₂ h₁ h₂ =>
    rw [smul_add, map_add, h₁, h₂, map_add, map_add, smul_add, smul_add]
    abel

theorem complexIm_smul (w : ℂ) (X : R.complexLieAlgebra) :
    R.complexIm (w • X) = w.im • R.complexRe X + w.re • R.complexIm X := by
  induction X using TensorProduct.inductionOn with
  | tmul z A =>
    rw [TensorProduct.smul_tmul', complexIm_tmul, complexRe_tmul, complexIm_tmul, smul_eq_mul,
      Complex.mul_im, add_smul, mul_smul, mul_smul, add_comm]
  | add X₁ X₂ h₁ h₂ =>
    rw [smul_add, map_add, h₁, h₂, map_add, map_add, smul_add, smul_add]
    abel

theorem complexRe_lie (Y : R.lieAlgebra) (X : R.complexLieAlgebra) :
    R.complexRe ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X⁆ = ⁅Y, R.complexRe X⁆ := by
  induction X using TensorProduct.inductionOn with
  | tmul z A =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, complexRe_tmul, complexRe_tmul, one_mul, lie_smul]
  | add X₁ X₂ h₁ h₂ =>
    have e : ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X₁ + X₂⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X₁⁆ + ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X₂⁆ :=
      lie_add ((1 : ℂ) ⊗ₜ[ℝ] Y) X₁ X₂
    rw [e, map_add, h₁, h₂, map_add, lie_add]

theorem complexIm_lie (Y : R.lieAlgebra) (X : R.complexLieAlgebra) :
    R.complexIm ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X⁆ = ⁅Y, R.complexIm X⁆ := by
  induction X using TensorProduct.inductionOn with
  | tmul z A =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, complexIm_tmul, complexIm_tmul, one_mul, lie_smul]
  | add X₁ X₂ h₁ h₂ =>
    have e : ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X₁ + X₂⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X₁⁆ + ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X₂⁆ :=
      lie_add ((1 : ℂ) ⊗ₜ[ℝ] Y) X₁ X₂
    rw [e, map_add, h₁, h₂, map_add, lie_add]

/-! ### `Ad(exp Y)` on eigenvectors of `ad(1 ⊗ Y)` -/

private local instance : IsTopologicalRing (R.lieAlgebra →L[ℝ] R.lieAlgebra) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := ↥R.lieAlgebra)).toNonUnitalSeminormedRing

/-- **`Ad(exp Y) X = e^c X` when `[1 ⊗ Y, X] = c X`.** -/
theorem complexAdjoint_exp_of_lie_eq_smul {Y : R.lieAlgebra} {X : R.complexLieAlgebra} {c : ℂ}
    (hX : ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X⁆ = c • X) :
    R.complexAdjoint (R.exp Y) X = Complex.exp c • X := by
  set A := R.complexRe X with hA
  set B := R.complexIm X with hB
  set D := R.continuousAd Y with hD
  have hpow : ∀ n : ℕ, (D ^ n) A = R.complexRe (c ^ n • X) ∧
      (D ^ n) B = R.complexIm (c ^ n • X) := by
    intro n
    induction n with
    | zero => simp [A, B]
    | succ n ih =>
      have h1 : ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, c ^ n • X⁆ = c ^ (n + 1) • X := by
        have e : ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, c ^ n • X⁆ = c ^ n • ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X⁆ :=
          lie_smul (c ^ n) ((1 : ℂ) ⊗ₜ[ℝ] Y) X
        rw [e, hX, smul_smul, pow_succ]
      constructor
      · rw [pow_succ']
        change D ((D ^ n) A) = _
        rw [ih.1, hD, continuousAd_apply, ← complexRe_lie, h1]
      · rw [pow_succ']
        change D ((D ^ n) B) = _
        rw [ih.2, hD, continuousAd_apply, ← complexIm_lie, h1]
  have hsumD : ∀ V : R.lieAlgebra,
      HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (D ^ n) V) (NormedSpace.exp D V) := by
    intro V
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) D
    simpa using (ContinuousLinearMap.apply ℝ R.lieAlgebra V).hasSum h
  have hsumC := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c
  rw [← Complex.exp_eq_exp_ℂ] at hsumC
  have hre : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * (c ^ n).re) (Complex.exp c).re := by
    simpa using Complex.reCLM.hasSum hsumC
  have him : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * (c ^ n).im) (Complex.exp c).im := by
    simpa using Complex.imCLM.hasSum hsumC
  have hexpA : NormedSpace.exp D A = (Complex.exp c).re • A - (Complex.exp c).im • B := by
    refine (hsumD A).unique ?_
    have := (hre.smul_const A).sub (him.smul_const B)
    refine this.congr_fun fun n => ?_
    rw [(hpow n).1, complexRe_smul, smul_sub, mul_smul, mul_smul]
  have hexpB : NormedSpace.exp D B = (Complex.exp c).im • A + (Complex.exp c).re • B := by
    refine (hsumD B).unique ?_
    have := (him.smul_const A).add (hre.smul_const B)
    refine this.congr_fun fun n => ?_
    rw [(hpow n).2, complexIm_smul, smul_add, mul_smul, mul_smul]
  conv_lhs => rw [eq_one_tmul_complexRe_add X]
  conv_rhs => rw [eq_one_tmul_complexRe_add (Complex.exp c • X)]
  rw [map_add, complexAdjoint_tmul, complexAdjoint_tmul, adjoint_exp_apply, adjoint_exp_apply,
    ← hD, ← hA, ← hB, hexpA, hexpB, complexRe_smul, complexIm_smul]

/-! ### Root characters on `exp(𝔥 ∩ ⁰𝔤)` -/

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- On a one-dimensional root space, `Ad(h)` acts by `ξ_α(h)`. -/
theorem complexAdjoint_eq_cartanRootCharacter_smul_of_finrank_one {α : 𝔥 →ₗ[ℝ] ℂ}
    (hd : Module.finrank ℂ (R.cartanRootSpace 𝔥 α) = 1) (h : R.cartanSubgroup 𝔥)
    {X : R.complexLieAlgebra} (hX : X ∈ R.cartanRootSpace 𝔥 α) :
    R.complexAdjoint ((h : R.zeroGroup) : G) X =
      ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) • X := by
  set T := R.cartanRootAction 𝔥 α h with hT
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 hd
  obtain ⟨c, hc⟩ := hv (T v)
  have hTc : T = c • LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨d, rfl⟩ := hv w
    rw [map_smul, ← hc, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  have hdet : ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) = c := by
    rw [cartanRootCharacter, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, ← hT, hTc,
      LinearMap.det_smul, LinearMap.det_id, hd, pow_one, mul_one]
  rw [hdet]
  have := congrArg Subtype.val (LinearMap.congr_fun hTc ⟨X, hX⟩)
  exact this

/-- **`ξ_α(exp Y) = e^{α(Y)}`** for `Y ∈ 𝔥 ∩ ⁰𝔤`, when the root space of `α` is
one-dimensional. -/
theorem cartanRootCharacter_cartanZeroExp_of_finrank_one {α : 𝔥 →ₗ[ℝ] ℂ}
    (hd : Module.finrank ℂ (R.cartanRootSpace 𝔥 α) = 1) (Y : R.cartanZeroLieAlgebra 𝔥)
    (b : R.cartanSubgroup 𝔥) (hb : (b : R.zeroGroup) = R.cartanZeroExp 𝔥 Y) :
    ((R.cartanRootCharacter 𝔥 α b : ℂˣ) : ℂ) =
      Complex.exp (α (R.cartanZeroToCartan 𝔥 Y)) := by
  obtain ⟨v, hv0, -⟩ := finrank_eq_one_iff'.1 hd
  have h1 := complexAdjoint_eq_cartanRootCharacter_smul_of_finrank_one hd b v.2
  have hbG : ((b : R.zeroGroup) : G) =
      R.exp ((R.cartanZeroToCartan 𝔥 Y : 𝔥) : R.lieAlgebra) := by
    rw [hb, coe_cartanZeroExp]
  have h2 : R.complexAdjoint ((b : R.zeroGroup) : G) (v : R.complexLieAlgebra) =
      Complex.exp (α (R.cartanZeroToCartan 𝔥 Y)) • (v : R.complexLieAlgebra) := by
    rw [hbG]
    exact complexAdjoint_exp_of_lie_eq_smul ((R.mem_cartanRootSpace 𝔥).1 v.2 _)
  have hv0' : (v : R.complexLieAlgebra) ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  exact smul_left_injective ℂ hv0' (h1.symm.trans h2)

end Langlands.RealReductive.RealReductiveGroup
