import Langlands.Representation.Archimedean.ComplexPrincipalSeriesExtension
import Langlands.Representation.Archimedean.PrincipalSeriesGKModule
import Mathlib.RepresentationTheory.Intertwining

open Langlands.LocalFactor.Archimedean

set_option autoImplicit false

namespace Langlands.Archimedean

open ComplexGramFormula ComplexPrincipalSeriesExtension

universe u

/-- In the compact picture, evaluation at the identity identifies maps into a
complex principal series with torus-equivariant linear functionals. -/
def ComplexPrincipalSeriesCompactFrobeniusStatement : Prop :=
  ∀ (n : ℕ) (ds : List ComplexCharacterData)
    {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V),
    (∀ (ℓ : V →ₗ[ℂ] ℂ) (v : V), Continuous fun k => ℓ (ρ k v)) →
    ∀ ℓ : V →ₗ[ℂ] ℂ,
      (∃! T : ρ.IntertwiningMap (complexStandardRep n ds), ∀ v,
        ((T v : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)) :
          Langlands.GeneralLinear n ℂ → ℂ) 1 = ℓ v) ↔
      ∀ (a : Fin n → ℂˣ) (v : V),
        ℓ (ρ (phaseMatrix a) v) =
          principalSeriesCharacter ℂ n (complexPositionCharacter ds)
            (fun i => phaseUnit (a i)) * ℓ v

end Langlands.Archimedean
