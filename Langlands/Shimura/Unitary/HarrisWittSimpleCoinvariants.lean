import Langlands.Algebra.FiniteDimensionalLieQuotient
import Langlands.Shimura.Unitary.HarrisWittCenterFiniteness

/-! # Simple Levi quotients of the Harris positive coinvariants -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping
open Langlands.Algebra.ParabolicCenterProjection (positiveRightIdeal)
open Langlands.Archimedean (IsIrreducibleLieRepresentation)
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I V : Type*} [DecidableEq I] [Fintype I] [AddCommGroup V] [Module ℂ V] (d : I) (r : ℕ)
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔩" => harrisWittLevi d r
local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- Every irreducible Harris matrix module with scalar centre action has a nonzero
finite-dimensional simple Levi quotient of its positive coinvariants. The
central character of this quotient extends the prescribed action along the
parabolic centre projection. -/
theorem exists_harrisWittSimpleCoinvariantCharacter
    (ρ : Representation ℂ (harrisKInfinity (r + 2) I d) V)
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (hirr : IsIrreducibleLieRepresentation π)
    (p : Subalgebra.center ℂ (U 𝔤) →ₐ[ℂ] Subalgebra.center ℂ (U 𝔩))
    (hp : ∀ z : Subalgebra.center ℂ (U 𝔤),
      (z : U 𝔤) - Langlands.Algebra.LieEnvelopingEquiv.map (𝔩).incl
        (p z : U 𝔩) ∈ positiveRightIdeal (harrisWittSplitElement d r))
    (κ : Subalgebra.center ℂ (U 𝔤) → ℂ)
    (hκ : ∀ z : Subalgebra.center ℂ (U 𝔤), lift ℂ π z = κ z • 1) :
    ∃ (P : Submodule ℂ (harrisWittCoinvariants d r π))
      (hP : ∀ X : 𝔩, P ≤ P.comap (harrisWittCoinvariantLie d r π X))
      (χ : Subalgebra.center ℂ (U 𝔩) →ₐ[ℂ] ℂ),
      FiniteDimensional ℂ (harrisWittCoinvariants d r π ⧸ P) ∧
      IsIrreducibleLieRepresentation (quotientLieAction (harrisWittCoinvariantLie d r π) P hP) ∧
      χ ∈ characterFibre p κ ∧
      ∀ z : Subalgebra.center ℂ (U 𝔩),
        lift ℂ (quotientLieAction (harrisWittCoinvariantLie d r π) P hP) z = χ z • 1 := by
  obtain ⟨hQfinite, hQnontrivial⟩ :=
    harrisWittCoinvariants_finite_nontrivial d r π hgk hirr _ (hκ (harrisWittCasimir d r))
  let := hQfinite
  let := hQnontrivial
  let πQ := harrisWittCoinvariantLie d r π
  obtain ⟨P, hP, hsimple⟩ := exists_irreducibleLieQuotient πQ
  let := hsimple.1
  let πE := quotientLieAction πQ P hP
  let χ := lieCentralCharacter πE hsimple
  have hχ := lift_eq_lieCentralCharacter_smul πE hsimple
  refine ⟨P, hP, χ, inferInstance, hsimple, ?_, hχ⟩
  intro z
  have hscalar : lift ℂ πE (p z) = κ z • 1 := by
    apply LinearMap.ext
    intro q
    obtain ⟨v, rfl⟩ := P.mkQ_surjective q
    change lift ℂ (quotientLieAction πQ P hP) (p z) (P.mkQ v) = κ z • P.mkQ v
    rw [quotientLieAction_lift_apply πQ P hP,
      harrisWittCoinvariantLie_lift_center d r π p hp κ hκ z]
    exact P.mkQ.map_smul (κ z) v
  exact smul_left_injective ℂ
    (one_ne_zero : (1 : Module.End ℂ (harrisWittCoinvariants d r π ⧸ P)) ≠ 0)
    ((hχ (p z)).symm.trans hscalar)

end Langlands.Shimura
