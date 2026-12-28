import Langlands.Endoscopy.Archimedean.TwistedInfinitesimalCharacter

/-! # Representatives of twists on a complex Cartan and their parameter orbits -/

noncomputable section
open Langlands.RealReductive Langlands.Algebra.HarishChandra Langlands.Algebra.LieEnvelopingEquiv

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

section
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] (H : LieSubalgebra ℂ L)
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)

/-- A Cartan representative of an action on the center lifts to a Lie
algebra automorphism preserving the Cartan. -/
def IsCartanRepresentative (ζ : Z ≃ₐ[ℂ] Z) (T : H ≃ₗ[ℂ] H) : Prop :=
  ∃ F : L ≃ₗ⁅ℂ⁆ L, center (enveloping F) = ζ ∧ ∀ x : H, F x.val = (T x).val

/-- The full set of parameters of a given character on the specified Cartan. -/
def parameterSet (χ : Z →ₐ[ℂ] ℂ) : Set (H →ₗ[ℂ] ℂ) :=
  {Λ | IsHarishChandraParameter H Λ χ}

end

/-- Every Lie automorphism has a representative on the chosen split Cartan
with the same action on the center. One pair of parameters related by a
central translation suffices to identify the translated and pulled-back orbits. -/
def CartanTwistRepresentativeStatement : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L), IsSplitCartan H →
    ∀ E : L ≃ₗ⁅ℂ⁆ L, let ζ := center (enveloping E)
    (∃ T, IsCartanRepresentative H ζ T) ∧
    ∀ (T : H ≃ₗ[ℂ] H), IsCartanRepresentative H ζ T →
      ∀ χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ,
        let χ' := χ.comp ζ.toAlgHom
        (fun Λ : H →ₗ[ℂ] ℂ => Λ.comp T.toLinearMap) '' parameterSet H χ = parameterSet H χ' ∧
        ∀ η : L →ₗ[ℂ] ℂ, (∀ X Y : L, η ⁅X, Y⁆ = 0) →
          (∃ Λ ∈ parameterSet H χ, Λ + η.comp H.incl.toLinearMap ∈ parameterSet H χ') →
          (fun Λ => Λ + η.comp H.incl.toLinearMap) '' parameterSet H χ = parameterSet H χ'

end Langlands.Endoscopy.Archimedean
