import Langlands.Algebra.EnvelopingCenterQuotients
import Langlands.Algebra.RankOneMatrixCoinvariantSpectrum
import Langlands.Shimura.Unitary.HarrisRankOneCoinvariants
import Langlands.Shimura.Unitary.HarrisWittLevi

/-! # The split spectrum for the Harris Witt factor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix
open Langlands.Algebra.UniversalEnveloping (lieActionSpan)
open Langlands.Algebra.LieEnvelopingEquiv (centerMapOfComplement map_generator)
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (d : I) (r : ℕ)

local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "U" => UniversalEnvelopingAlgebra ℂ

private theorem wittComplement_lie (X : 𝔤) (Y : Mat) :
    ⁅X - harrisWittLie d r (harrisWittProjection d r X), harrisWittLie d r Y⁆ = 0 := by
  let Z := X - harrisWittLie d r (harrisWittProjection d r X)
  have hZ : Z.matrices d = 0 := by simp [Z, harrisWittProjection]
  change ⁅Z, harrisWittLie d r Y⁆ = 0
  apply HarrisLieAlgebra.ext
  · change Z.factor * 0 - 0 * Z.factor = 0
    rw [mul_zero, zero_mul, sub_zero]
  · funext i
    rw [HarrisLieAlgebra.matrices_lie, harrisWittLie_matrices, Pi.sub_apply,
      Pi.mul_apply, Pi.mul_apply]
    change _ = (0 : Mat)
    by_cases hi : i = d
    · subst i
      simp [hZ]
    · simp [Pi.single_eq_of_ne hi]

/-- The distinguished Witt factor carries its enveloping center to the Harris center. -/
def harrisWittCenterMap :
    Subalgebra.center ℂ (U Mat) →ₐ[ℂ] Subalgebra.center ℂ (U 𝔤) :=
  centerMapOfComplement (harrisWittLie d r) (harrisWittProjection d r) (wittComplement_lie d r)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (π : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ V)
  (σ : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ W)

private theorem lift_comp_harrisWittLie :
    lift ℂ (π.comp (harrisWittLie d r)) = (lift ℂ π).comp (harrisWittEnveloping d r) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  refine LieHom.ext fun X => ?_
  change lift ℂ (π.comp (harrisWittLie d r)) (ι ℂ X) =
    lift ℂ π (harrisWittEnveloping d r (ι ℂ X))
  simp only [map_generator, lift_ι_apply, LieHom.comp_apply]

/-- The model positive action span and the positive Witt action span agree. -/
theorem positiveCoinvariantSpan_harrisWittLie :
    positiveCoinvariantSpan (π.comp (harrisWittLie d r)) =
      lieActionSpan (π.comp (harrisWittPositive d r).incl) := by
  let e := harrisWittPositiveEquiv d r
  unfold positiveCoinvariantSpan lieActionSpan
  apply le_antisymm
  · exact iSup_le fun X => le_iSup_of_le (e X) (by rfl)
  · apply iSup_le
    intro Y
    obtain ⟨X, rfl⟩ := e.surjective Y
    exact le_iSup_of_le X (by rfl)

/-- A finite-dimensional positive Witt quotient has no critical split exponent
when the Harris action shares its scalar central action with a nonzero
finite-dimensional module. -/
theorem re_ne_of_hasEigenvalue_harrisWittCoinvariantSplit
    [FiniteDimensional ℂ (harrisWittCoinvariants d r π)]
    [FiniteDimensional ℂ W] [Nontrivial W]
    (hcentral : ∀ z : Subalgebra.center ℂ (U 𝔤), ∃ c : ℂ,
      lift ℂ π z = c • 1 ∧ lift ℂ σ z = c • 1)
    {δ : ℂ} (hδ : (positiveCoinvariantSplit (π.comp (harrisWittLie d r))).HasEigenvalue δ) :
    δ.re ≠ (r + 1 : ℕ) := by
  let : FiniteDimensional ℂ (V ⧸ positiveCoinvariantSpan (π.comp (harrisWittLie d r))) := by
    rw [positiveCoinvariantSpan_harrisWittLie]
    exact inferInstanceAs (FiniteDimensional ℂ (harrisWittCoinvariants d r π))
  apply re_ne_of_hasEigenvalue_positiveCoinvariantSplit _ (σ.comp (harrisWittLie d r)) _ hδ
  intro z
  obtain ⟨c, hπ, hσ⟩ := hcentral (harrisWittCenterMap d r z)
  refine ⟨c, ?_, ?_⟩
  · rw [lift_comp_harrisWittLie]
    exact hπ
  · rw [lift_comp_harrisWittLie]
    exact hσ

end Langlands.Shimura
