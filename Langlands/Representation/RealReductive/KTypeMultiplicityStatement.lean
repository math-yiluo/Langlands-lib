import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup
import Mathlib.RepresentationTheory.Irreducible

/-!
# Multiplicities of compact types

Additivity and determination of the compact restriction by the multiplicities of its types.
-/

namespace Langlands.RealReductive

open Langlands.Archimedean

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For the Harish-Chandra pair of `R`, the multiplicity of each irreducible compact type
is finite on admissible modules, additive on short exact sequences, and gives a homomorphism
on the finite-length Grothendieck group. All multiplicities determine the compact restriction. -/
def KTypeMultiplicityStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  let IsKType := fun (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ) =>
    Continuous τ ∧
      Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toRingEquiv.toMonoidHom.comp τ)
  let multiplicity := fun (X : GKModule.{u, v, w} R) (d : ℕ)
      (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ) =>
    (Module.finrank ℂ (gkIntertwiners X.compactAction d τ) : ℤ)
  (∀ (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ), IsKType d τ →
    (∀ X : GKModule.{u, v, w} R, X.IsAdmissible →
      FiniteDimensional ℂ (gkIntertwiners X.compactAction d τ)) ∧
    (∀ (X Y Z : GKModule.{u, v, w} R) (f : X.Space →ₗ[ℂ] Y.Space)
      (g : Y.Space →ₗ[ℂ] Z.Space),
      X.IsAdmissible → Y.IsAdmissible → Z.IsAdmissible → GKModule.IsShortExact f g →
      multiplicity Y d τ = multiplicity X d τ + multiplicity Z d τ) ∧
    (∃ n : grothendieckGroup.{u, v, w} R →+ ℤ,
      ∀ X : FiniteLengthHarishChandraModule.{u, v, w} R,
        n (grothendieckGroup.ofObject R X) = multiplicity X.val d τ)) ∧
  ∀ (X Y : GKModule.{u, v, w} R), X.IsAdmissible → Y.IsAdmissible →
    (∀ (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ), IsKType d τ →
      multiplicity X d τ = multiplicity Y d τ) →
    ∃ e : X.Space ≃ₗ[ℂ] Y.Space,
      ∀ (k : R.maximalCompact) (x : X.Space), e (X.compactAction k x) = Y.compactAction k (e x)

end Langlands.RealReductive
