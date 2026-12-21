import Langlands.Algebra.HarishChandra.ParabolicIndependenceStatement
import Langlands.Algebra.SymmetricAlgebraEnvelopingSymmetrization
import Mathlib.LinearAlgebra.Determinant

/-! # Harish-Chandra's map for a regular twist of a Cartan subalgebra

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.1.4–IX.1.5. For a Lie algebra automorphism `σ` normalizing a split Cartan
subalgebra `𝔥` (the automorphism `ad γ` of a regular element `γ` of a twisted
maximal torus), the map `Γ_σ` sends `X₁ ⋯ Xₐ ⊗ H` to
`(R_{σ X₁} - L_{X₁}) ⋯ (R_{σ Xₐ} - L_{Xₐ}) H`. -/

noncomputable section

set_option autoImplicit false

open LieModule TensorProduct

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v w

section Definitions

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] (H : LieSubalgebra ℂ L)

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The sum `𝔮` of the nonzero weight spaces of `𝔥` in `𝔤`. For a Cartan subalgebra of a
reductive Lie algebra this is the span of the nilradicals of a Borel subalgebra containing
`𝔥` and of its opposite. -/
def rootSubmodule : Submodule ℂ L :=
  ⨆ (χ : H → ℂ) (_ : χ ≠ 0), (weightSpace L χ : Submodule ℂ L)

/-- The symmetric tensors in the tensor algebra: the span of the tensor powers `x ⊗ ⋯ ⊗ x`.
In characteristic zero this is the image of the symmetrization of `Sym(M)`. -/
def symmetricTensors (M : Type w) [AddCommGroup M] [Module ℂ M] :
    Submodule ℂ (TensorAlgebra ℂ M) :=
  Submodule.span ℂ (Set.range fun p : M × ℕ => TensorAlgebra.ι ℂ p.1 ^ p.2)

variable {H}

/-- The operator `R_{σ X} - L_X : Y ↦ Y σ(X) - X Y` on the enveloping algebra. -/
def twistedCommutator (σ : L →ₗ[ℂ] L) : L →ₗ[ℂ] Module.End ℂ U :=
  (LinearMap.mul ℂ U).flip ∘ₗ (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap ∘ₗ σ -
    LinearMap.mul ℂ U ∘ₗ (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap

variable (H) in
/-- The extension of `X ↦ R_{σ X} - L_X` from `𝔮` to its tensor algebra: a word
`X₁ ⊗ ⋯ ⊗ Xₐ` acts by the composite `(R_{σ X₁} - L_{X₁}) ∘ ⋯ ∘ (R_{σ Xₐ} - L_{Xₐ})`. -/
def twistedCommutatorAlgebra (σ : L →ₗ[ℂ] L) :
    TensorAlgebra ℂ (rootSubmodule H) →ₐ[ℂ] Module.End ℂ U :=
  TensorAlgebra.lift ℂ (twistedCommutator σ ∘ₗ (rootSubmodule H).subtype)

variable (H) in
/-- The polynomial algebra `Sym(𝔥)` inside `U(𝔤)`. The normalized symmetrization is the
product embedding on the abelian `𝔥`. -/
def cartanEnveloping : SymmetricAlgebra ℂ H →ₗ[ℂ] U :=
  Langlands.Algebra.UniversalEnveloping.symmetricAlgebraSymmetrize ℂ L ∘ₗ
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L) ∘ₗ H.toSubmodule.subtype)).toLinearMap

variable (H) in
/-- Harish-Chandra's map `Γ_σ : Tens(𝔮) ⊗ Sym(𝔥) → U(𝔤)`,
`X₁ ⋯ Xₐ ⊗ H ↦ (R_{σ X₁} - L_{X₁}) ⋯ (R_{σ Xₐ} - L_{Xₐ}) H`. -/
def harishChandraMap (σ : L →ₗ[ℂ] L) :
    TensorAlgebra ℂ (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H →ₗ[ℂ] U :=
  TensorProduct.lift
    ((LinearMap.id.compl₂ (cartanEnveloping H)) ∘ₗ (twistedCommutatorAlgebra H σ).toLinearMap)

variable (H) in
/-- The restriction of `Γ_σ` to `Sym(𝔮) ⊗ Sym(𝔥)`, with `Sym(𝔮)` the symmetric tensors. -/
def symmetricHarishChandraMap (σ : L →ₗ[ℂ] L) :
    symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H →ₗ[ℂ] U :=
  harishChandraMap H σ ∘ₗ TensorProduct.map (symmetricTensors (rootSubmodule H)).subtype
    LinearMap.id

variable (H) in
/-- The Lie algebra form of the regularity of `γ` in a twisted maximal torus: `σ = ad γ`
normalizes `𝔥`, and every vector of `𝔤` fixed by `σ` lies in `𝔥`. -/
def IsRegularTwist (σ : L ≃ₗ⁅ℂ⁆ L) : Prop :=
  (∀ h : L, h ∈ H → σ h ∈ H) ∧ ∀ x : L, σ x = x → x ∈ H

open Classical in
variable (H) in
/-- The determinant `D_⋆(σ) = det(1 - σ | 𝔮)`, set to zero when `σ` does not preserve `𝔮`.
For `σ = ad γ` this is `∏_{α ∈ Σ(T)_θ} ∏_{ζ ∈ ζ_{n_α}} (1 - ζ ν_{(α)}(γ))`. -/
def starDiscriminant (σ : L →ₗ[ℂ] L) : ℂ :=
  if h : ∀ x ∈ rootSubmodule H, σ x ∈ rootSubmodule H then
    LinearMap.det ((LinearMap.id - σ).restrict
      (p := rootSubmodule H) (q := rootSubmodule H)
      (fun x hx => (rootSubmodule H).sub_mem hx (h x hx)))
  else 0

end Definitions

/-- Mœglin–Waldspurger IX.1.5, printed pp. 988–989, Harish-Chandra's lemma: for a regular
twist `σ` of a split Cartan subalgebra `𝔥` of a finite-dimensional complex Lie algebra `𝔤`,
the restriction of `Γ_σ` to `Sym(𝔮) ⊗ Sym(𝔥)` is a linear isomorphism onto `U(𝔤)`.
Moreover `σ` preserves `𝔮` and `D_⋆(σ) ≠ 0`. -/
def HarishChandraMapStatement : Prop :=
  ∀ (L : Type v) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L), Langlands.Algebra.HarishChandra.IsSplitCartan H →
    ∀ σ : L ≃ₗ⁅ℂ⁆ L, IsRegularTwist H σ →
      (∀ x ∈ rootSubmodule H, σ x ∈ rootSubmodule H) ∧
      starDiscriminant H σ.toLieHom.toLinearMap ≠ 0 ∧
      Function.Bijective (symmetricHarishChandraMap H σ.toLieHom.toLinearMap)

end Langlands.Stabilization.Local.Archimedean
