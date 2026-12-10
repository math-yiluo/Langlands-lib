import Langlands.Representation.RealReductive.Cohomology
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# Twisted pseudo-coefficients of the cohomological representation of `GL_n(ℂ)`

For the involution `θ(g) = (J g* J)⁻¹` of `GL_n(ℂ)`, a strictly decreasing weight `κ`, the
representation `ξ` of highest weight `(κ, -w₀κ)` extended by `θ_ξ`, and a function `φ` whose
twisted traces are the twisted Euler–Poincaré numbers `ep(θ, ρ ⊗ ξ)` (the Lefschetz trace
identity), the proposition gives the trace normalization of `φ`: the multiple
`φ_I = ep(θ, π_κ ⊗ ξ; I, θ_ξ)⁻¹ φ` has twisted trace `1` on `(π_κ, I)` and `0` on the unitary
irreducible representations without the infinitesimal character of `π_κ`. The identity alone
does not make `φ` a test function, since changing `φ` on a Haar-null set changes no trace. If
`φ` is moreover smooth, compactly supported and bi-`K`-finite, `φ_I` is a twisted
pseudo-coefficient of `(π_κ, I)` in Clozel's sense (Clozel 1991, (3.16) and
Proposition 3.6).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.Archimedean MeasureTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

set_option autoImplicit false

universe w w₂

/-- **Twisted pseudo-coefficients of the cohomological representation of `GL_n(ℂ)`**
(Clozel 1991, (3.16), printed p. 113, and Proposition 3.6 with its proof, printed p. 114).
The data `σ, J, θ, R, dθ, κ, F, ξ, (ρF, dF), θ_F, θ_FK` are those of
`TwistedEulerPoincareValueStatement`. Let `μG` be a Haar measure on `GL_n(ℂ)` and `φ` a
function with `tr(ρ(φ) I) = ep(θ, ρ ⊗ F; I, θ_F)` for every admissible Hilbert representation
`ρ` whose Harish-Chandra module has finite length and every intertwiner `I` of `ρ` with
`ρ ∘ θ` with `I² = 1` (the identity of the Lefschetz functions). Let `P₀` be a unitary
irreducible representation with the infinitesimal character of highest weight `(-w₀κ, κ)`,
`V₀` a Hilbert representation isomorphic to it, `I₀` an intertwiner of `V₀` with `V₀ ∘ θ` with
`I₀² = 1`, and `e₀ = ep(θ, V₀ ⊗ F; I₀, θ_F)`. Then `e₀ ≠ 0`, and `φ_{I₀} = e₀⁻¹ φ` satisfies
(1) `tr(V₀(φ_{I₀}) I₀) = 1`;
(2) `tr(V(φ_{I₀}) I) = 0` for every Hilbert representation `V` isomorphic to a unitary
irreducible `P` without the infinitesimal character of highest weight `(-w₀κ, κ)` and every
intertwiner `I` of `V` with `V ∘ θ` with `I² = 1`;
(3) `tr(ρ(φ_{I₀}) I) = ep(θ, ρ ⊗ F; I, θ_F) / e₀` for every admissible `ρ` of finite length
and every intertwiner `I` of `ρ` with `ρ ∘ θ` with `I² = 1`. -/
def TwistedPseudoCoefficientStatement (n : ℕ) : Prop :=
  ∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) →
  ∀ (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)), (∀ g, R.toUnits g = g) →
    (∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a) →
  ∀ (dθ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra),
    (∀ X Y : R.lieAlgebra, (Y : MatrixAlgebra n) = -σ (X : MatrixAlgebra n) →
      dθ ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y) →
  ∀ κ : Fin n → ℤ, StrictAnti κ →
  ∀ (F : HilbertRepresentation.{0, w₂} (ComplexGroup n)), FiniteDimensional ℂ F.Space →
  ∀ (ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ F.Space),
    IsIrreducibleLieRepresentation ξ →
    IsHarrisUnitaryHighestWeight ξ (fun b => baseChangeWeight κ (!b)) →
    (∀ (c : ℝ → ComplexGroup n) (X : MatrixAlgebra n), IsComplexTangent c X →
      ∀ x : F.Space, HasDerivAt (fun t => F.action (c t) x) (ξ (complexification X) x) 0) →
  ∀ (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
    IsHarishChandraModuleOf R F.toFrechet ρF dF →
  ∀ (θF : F.Space →L[ℂ] F.Space),
    (∀ g : ComplexGroup n, θF ∘L F.action g = F.action (σ.inverseUnits g) ∘L θF) →
    θF ∘L θF = ContinuousLinearMap.id ℂ F.Space →
  ∀ (θFK : harishChandraSpace R F.toFrechet →ₗ[ℂ] harishChandraSpace R F.toFrechet),
    (∀ x, (θFK x : F.toFrechet.Space) = θF (x : F.toFrechet.Space)) →
  ∀ (μG : Measure (ComplexGroup n)), μG.IsHaarMeasure →
  ∀ φ : ComplexGroup n → ℂ,
    (∀ (V : HilbertRepresentation.{0, w} (ComplexGroup n)),
      IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρK : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρK dρ),
        (GKModule.ofRepresentation V.toFrechet ρK dρ h).HasFiniteLength →
      ∀ (I : V.Space →L[ℂ] V.Space),
        (∀ g : ComplexGroup n, I ∘L V.action g = V.action (σ.inverseUnits g) ∘L I) →
        I ∘L I = ContinuousLinearMap.id ℂ V.Space →
      ∀ (IK : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet),
        (∀ x, (IK x : V.toFrechet.Space) = I (x : V.toFrechet.Space)) →
      ∃ e : ℂ, R.HasTwistedEulerPoincare ρK dρ ρF dF dθ (TensorProduct.map IK θFK) e ∧
        HasTrace V.action μG φ I e) →
  ∀ (P₀ : ComplexGroupRepresentation n),
    HasInfinitesimalCharacterOfWeight P₀.lie (baseChangeWeight κ) →
  ∀ (V₀ : HilbertRepresentation.{0, w} (ComplexGroup n)) (U₀ : V₀.Space ≃L[ℂ] P₀.Space),
    (∀ (g : ComplexGroup n) (x : V₀.Space), U₀ (V₀.action g x) = P₀.action g (U₀ x)) →
  ∀ (ρK₀ : Representation ℂ R.maximalCompact (harishChandraSpace R V₀.toFrechet))
    (dρ₀ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V₀.toFrechet)),
    IsHarishChandraModuleOf R V₀.toFrechet ρK₀ dρ₀ →
  ∀ (I₀ : V₀.Space →L[ℂ] V₀.Space),
    (∀ g : ComplexGroup n, I₀ ∘L V₀.action g = V₀.action (σ.inverseUnits g) ∘L I₀) →
    I₀ ∘L I₀ = ContinuousLinearMap.id ℂ V₀.Space →
  ∀ (IK₀ : harishChandraSpace R V₀.toFrechet →ₗ[ℂ] harishChandraSpace R V₀.toFrechet),
    (∀ x, (IK₀ x : V₀.toFrechet.Space) = I₀ (x : V₀.toFrechet.Space)) →
  ∀ e₀ : ℂ, R.HasTwistedEulerPoincare ρK₀ dρ₀ ρF dF dθ (TensorProduct.map IK₀ θFK) e₀ →
    e₀ ≠ 0 ∧
    HasTrace V₀.action μG (fun g => e₀⁻¹ * φ g) I₀ 1 ∧
    (∀ (P : ComplexGroupRepresentation n),
      ¬ HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ) →
      ∀ (V : HilbertRepresentation.{0, w} (ComplexGroup n)) (U : V.Space ≃L[ℂ] P.Space),
        (∀ (g : ComplexGroup n) (x : V.Space), U (V.action g x) = P.action g (U x)) →
      ∀ (I : V.Space →L[ℂ] V.Space),
        (∀ g : ComplexGroup n, I ∘L V.action g = V.action (σ.inverseUnits g) ∘L I) →
        I ∘L I = ContinuousLinearMap.id ℂ V.Space →
        HasTrace V.action μG (fun g => e₀⁻¹ * φ g) I 0) ∧
    (∀ (V : HilbertRepresentation.{0, w} (ComplexGroup n)),
      IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρK : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρK dρ),
        (GKModule.ofRepresentation V.toFrechet ρK dρ h).HasFiniteLength →
      ∀ (I : V.Space →L[ℂ] V.Space),
        (∀ g : ComplexGroup n, I ∘L V.action g = V.action (σ.inverseUnits g) ∘L I) →
        I ∘L I = ContinuousLinearMap.id ℂ V.Space →
      ∀ (IK : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet),
        (∀ x, (IK x : V.toFrechet.Space) = I (x : V.toFrechet.Space)) →
      ∃ e : ℂ, R.HasTwistedEulerPoincare ρK dρ ρF dF dθ (TensorProduct.map IK θFK) e ∧
        HasTrace V.action μG (fun g => e₀⁻¹ * φ g) I (e / e₀))

end Langlands.RealReductive
