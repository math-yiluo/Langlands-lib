import Langlands.Endoscopy.RationalPullback
import Langlands.Automorphic.Ambient
import Langlands.Global.AdelicGLInverseTranspose

/-! # Rational pullback on the adelic general linear group -/

noncomputable section

namespace Langlands.Endoscopy.RationalPullback

open NumberField IsDedekindDomain Langlands.Global Langlands.Automorphic Langlands.GeneralLinear

universe u

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

/-- The actual diagonal subgroup of `GLₙ(𝔸_F)`. -/
abbrev glRational := (AdelicGL.rational F n).range

/-- Changing the index of rational invariance from `GLₙ(F)` to its diagonal image
leaves the underlying function on the adelic group unchanged. -/
def glFunctions : RationalInvariantFunctions F n ≃ₗ[ℂ] Functions (glRational F n) where
  toFun φ := ⟨φ.val, by
    rintro ⟨_, γ, rfl⟩ g
    exact rational_invariance F n φ γ g⟩
  invFun φ := ⟨φ.val, fun γ g => φ.property ⟨_, γ, rfl⟩ g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The adelic automorphism `g ↦ (g⁻¹)ᵀ`. -/
abbrev glTwist : AdelicGL F n ≃ₜ* AdelicGL F n :=
  inverseTransposeContinuous n (AdeleRing (𝓞 F) F)

/-- Inverse transpose acts on the actual rational subgroup, in both directions. -/
theorem glTwist_mem (x : AdelicGL F n) :
    glTwist F n x ∈ glRational F n ↔ x ∈ glRational F n := by
  constructor
  · rintro ⟨γ, h⟩
    refine ⟨inverseTranspose n F γ, ?_⟩
    rw [← inverseTranspose_rational, h]
    exact inverseTranspose_involutive n _ x
  · rintro ⟨γ, rfl⟩
    exact ⟨inverseTranspose n F γ, (inverseTranspose_rational γ).symm⟩

/-- The weighted inverse-transpose action on the Library's rational invariant functions,
with rational choice `dθ` and adelic argument `aθ`. -/
def glAction (ω : AdelicGL F n →* Circle) (hω : ∀ γ ∈ glRational F n, ω γ = 1)
    (d : RationalGL F n) (a : AdelicGL F n) :
    RationalInvariantFunctions F n →ₗ[ℂ] RationalInvariantFunctions F n :=
  (glFunctions F n).symm.toLinearMap.comp
    ((action (glRational F n) (glTwist F n).toMulEquiv (glTwist_mem F n) ω hω
      ⟨_, d, rfl⟩ a).comp (glFunctions F n).toLinearMap)

/-- The ordinary action in the identity chart with trivial character. -/
def glOrdinary (d : RationalGL F n) (a : AdelicGL F n) :
    RationalInvariantFunctions F n →ₗ[ℂ] RationalInvariantFunctions F n :=
  (glFunctions F n).symm.toLinearMap.comp
    ((action (glRational F n) (MulEquiv.refl _) (fun _ => Iff.rfl) 1 (fun _ _ => rfl)
      ⟨_, d, rfl⟩ a).comp (glFunctions F n).toLinearMap)

end Langlands.Endoscopy.RationalPullback
