import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviDerivative
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRestriction

/-!
# Twisting functions by a determinant character

Multiplication by the determinant character preserves compact finiteness.
Under this multiplication, each right derivative changes by a scalar.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear LeviTensor

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {n : ℕ}

/-- Multiply functions on `GL_n(F)` by the absolute determinant to exponent `s`. -/
def determinantTwist (s : ℝ) :
    (Langlands.GeneralLinear n F → ℂ) ≃ₗ[ℂ] (Langlands.GeneralLinear n F → ℂ) where
  toFun f := detCharacter F n (s : ℂ) * f
  map_add' f h := by ext g; exact mul_add _ _ _
  map_smul' c f := by ext g; exact mul_left_comm _ _ _
  invFun f := detCharacter F n (-(s : ℂ)) * f
  left_inv f := by
    funext g
    change detCharacter F n (-(s : ℂ)) g * (detCharacter F n s g * f g) = f g
    rw [detCharacter_neg, ← mul_assoc, inv_mul_cancel₀ (detCharacter_ne_zero n s g), one_mul]
  right_inv f := by
    funext g
    change detCharacter F n s g * (detCharacter F n (-(s : ℂ)) g * f g) = f g
    rw [detCharacter_neg, ← mul_assoc, mul_inv_cancel₀ (detCharacter_ne_zero n s g), one_mul]

@[simp] theorem determinantTwist_apply (s : ℝ) (f : Langlands.GeneralLinear n F → ℂ)
    (g : Langlands.GeneralLinear n F) :
    determinantTwist s f g = detCharacter F n s g * f g := rfl

theorem determinantTwist_symm (s : ℝ) :
    (determinantTwist (F := F) (n := n) s).symm = determinantTwist (-s) := by
  ext f g
  change detCharacter F n (-(s : ℂ)) g * f g =
    detCharacter F n ((-s : ℝ) : ℂ) g * f g
  rw [Complex.ofReal_neg]

theorem determinantTwist_smooth (s : ℝ) {f : Langlands.GeneralLinear n F → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (determinantTwist s f) := by
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
    ((contMDiff_detCharacter n (s : ℂ)).prodMk_space hf)

theorem determinantTwist_rightTranslation (s : ℝ) (g : Langlands.GeneralLinear n F)
    (f : Langlands.GeneralLinear n F → ℂ) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g (determinantTwist s f) =
      detCharacter F n s g •
        determinantTwist s (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g f) := by
  funext h
  change detCharacter F n s (h * g) * f (h * g) =
    detCharacter F n s g * (detCharacter F n s h * f (h * g))
  rw [detCharacter_mul]
  ring

theorem determinantTwist_rightTranslation_compact (s : ℝ)
    {g : Langlands.GeneralLinear n F} (hg : g ∈ unitaryCompact F n)
    (f : Langlands.GeneralLinear n F → ℂ) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g (determinantTwist s f) =
      determinantTwist s (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g f) := by
  rw [determinantTwist_rightTranslation, detCharacter_eq_one (s : ℂ) hg, one_smul]

theorem determinantTwist_rightDerivative (s : ℝ) (X : Matrix (Fin n) (Fin n) F)
    {f : Langlands.GeneralLinear n F → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) :
    rightDerivative (matrixModel F n) X (determinantTwist s f) =
      determinantTwist s
        (rightDerivative (matrixModel F n) X f +
          rightDerivative (matrixModel F n) X (detCharacter F n (s : ℂ)) 1 • f) := by
  have hχ := contMDiff_detCharacter (F := F) n (s : ℂ)
  funext g
  change rightDerivative (matrixModel F n) X (detCharacter F n (s : ℂ) * f) g = _
  rw [rightDerivative_mul hχ hf, rightDerivative_of_map_mul hχ
    (detCharacter_mul n (s : ℂ)), determinantTwist_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem determinantTwist_mem_kFiniteVectors (s : ℝ) {f : Langlands.GeneralLinear n F → ℂ}
    (hf : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F))
        (unitaryCompact F n)) :
    determinantTwist s f ∈ kFiniteVectors
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F)) (unitaryCompact F n) := by
  let ρ := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F)
  let W := Submodule.span ℂ (Set.range fun k : unitaryCompact F n => ρ k.val f)
  let : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp hf
  apply (mem_kFiniteVectors_iff _ _ _).mpr
  refine Submodule.finiteDimensional_of_le (S₂ := W.map (determinantTwist s).toLinearMap) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨ρ k.val f, Submodule.subset_span ⟨k, rfl⟩,
    (determinantTwist_rightTranslation_compact s k.property f).symm⟩

/-- Determinant multiplication identifies the compact-finite parts of spaces it maps
onto one another. -/
def determinantTwistKFinite (s : ℝ) {V W : Submodule ℂ (Langlands.GeneralLinear n F → ℂ)}
    (h : V.map (determinantTwist s).toLinearMap = W) :
    kFiniteFunctions V (unitaryCompact F n) ≃ₗ[ℂ] kFiniteFunctions W (unitaryCompact F n) := by
  let T := determinantTwist (F := F) (n := n) s
  let A := (T.toLinearMap.comp (kFiniteFunctions V (unitaryCompact F n)).subtype).codRestrict
    (kFiniteFunctions W (unitaryCompact F n)) fun f =>
      ⟨h ▸ ⟨f.val, f.property.1, rfl⟩, determinantTwist_mem_kFiniteVectors s f.property.2⟩
  refine LinearEquiv.ofBijective A ⟨fun f f' he => Subtype.ext (T.injective
    (congrArg Subtype.val he)), ?_⟩
  intro y
  have hy : y.val ∈ V.map T.toLinearMap := h.symm ▸ y.property.1
  obtain ⟨x, hx, hxy⟩ := hy
  have he : x = determinantTwist (-s) y.val := by
    rw [← determinantTwist_symm, ← hxy]
    exact (T.symm_apply_apply x).symm
  refine ⟨⟨x, hx, ?_⟩, Subtype.ext hxy⟩
  rw [he]
  exact determinantTwist_mem_kFiniteVectors (-s) y.property.2

@[simp] theorem determinantTwistKFinite_apply (s : ℝ)
    {V W : Submodule ℂ (Langlands.GeneralLinear n F → ℂ)}
    (h : V.map (determinantTwist s).toLinearMap = W)
    (v : kFiniteFunctions V (unitaryCompact F n)) :
    (determinantTwistKFinite s h v).val = determinantTwist s v.val := rfl

section Actions

variable {V W : Submodule ℂ (Langlands.GeneralLinear n F → ℂ)} {s : ℝ}
  (h : V.map (determinantTwist s).toLinearMap = W)
  (hVK : ∀ g ∈ unitaryCompact F n, ∀ f ∈ V,
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g f ∈ V)
  (hWK : ∀ g ∈ unitaryCompact F n, ∀ f ∈ W,
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g f ∈ W)

theorem determinantTwistKFinite_rep (k : Matrix.unitaryGroup (Fin n) F)
    (f : kFiniteFunctions V (unitaryCompact F n)) :
    kFiniteRep W hWK k (determinantTwistKFinite s h f) =
      determinantTwistKFinite s h (kFiniteRep V hVK k f) := by
  apply Subtype.ext
  simp only [kFiniteRep_apply_coe, determinantTwistKFinite_apply]
  exact determinantTwist_rightTranslation_compact s k.property f.val

/-- The derivative at the identity of the twisting character, extended complex linearly. -/
def determinantTwistDifferential (F : Type) [RCLike F] (n : ℕ) (s : ℝ) :
    (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F) →ₗ[ℂ] ℂ :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
      (mfderiv (matrixModel F n) 𝓘(ℝ, ℂ)
        (fun g => detCharacter F n (s : ℂ) (1 * g)) 1).toLinearMap)

theorem determinantTwistDifferential_one_tmul (s : ℝ) (X : Matrix (Fin n) (Fin n) F) :
    determinantTwistDifferential F n s (1 ⊗ₜ[ℝ] X) =
      rightDerivative (matrixModel F n) X (detCharacter F n (s : ℂ)) 1 := by
  simp only [determinantTwistDifferential, TensorProduct.AlgebraTensorModule.lift_tmul,
    LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
  rfl

variable
  (hV : ∀ f ∈ V, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f)
  (hW : ∀ f ∈ W, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f)
  (hVX : ∀ X : Matrix (Fin n) (Fin n) F, ∀ f ∈ V,
    rightDerivative (matrixModel F n) X f ∈ V)
  (hWX : ∀ X : Matrix (Fin n) (Fin n) F, ∀ f ∈ W,
    rightDerivative (matrixModel F n) X f ∈ W)

theorem determinantTwistKFinite_lie (X : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F)
    (f : kFiniteFunctions V (unitaryCompact F n)) :
    kFiniteLie W hW hWK hWX X (determinantTwistKFinite s h f) =
      determinantTwistKFinite s h (kFiniteLie V hV hVK hVX X f) +
        determinantTwistDifferential F n s X • determinantTwistKFinite s h f := by
  have hone (Y : Matrix (Fin n) (Fin n) F) :
      kFiniteLie W hW hWK hWX (1 ⊗ₜ[ℝ] Y) (determinantTwistKFinite s h f) =
        determinantTwistKFinite s h (kFiniteLie V hV hVK hVX (1 ⊗ₜ[ℝ] Y) f) +
          determinantTwistDifferential F n s (1 ⊗ₜ[ℝ] Y) • determinantTwistKFinite s h f := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, determinantTwistKFinite_apply,
      kFiniteLie_one_tmul_apply_coe, determinantTwistDifferential_one_tmul]
    rw [determinantTwist_rightDerivative s Y (hV _ f.property.1), map_add, map_smul]
  induction X using TensorProduct.inductionOn with
  | tmul z Y =>
    have he : z ⊗ₜ[ℝ] Y = z • (1 ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [he, map_smul, LinearMap.smul_apply, hone, smul_add, smul_smul, smul_eq_mul]
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY, add_smul]
    abel

end Actions

end Langlands.NormalizedIntertwining.Archimedean
