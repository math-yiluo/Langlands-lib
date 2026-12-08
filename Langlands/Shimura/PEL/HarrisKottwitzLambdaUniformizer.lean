import Langlands.Cohomology.DivisibleSystem.PowerReductionTransport
import Langlands.Geometry.EtaleProductRingProjection
import Langlands.Shimura.PEL.HarrisCoefficientPrimeValuation
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdicRepresentation

/-! # The uniformizer-power system for the Harris λ-factor -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Langlands.Cohomology.PowerReductionRefinement
open Langlands.Geometry.EtaleCohomologyAction Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtaleProductRingProjection
open Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] [NumberField K] {p : FinitePlace ℚ}
variable (l : FinitePlacesAbove K p) {X : Scheme.{0}}

local notation "Rcoeff" => HarrisCoefficientIntegers K p
local notation "O" => CoefficientIntegers l.1
local notation "Kλ" => FiniteCompletion K l.1
local notation "factors" => fun j : FinitePlacesAbove K p => CoefficientIntegers j.1
local notation "ev" => Pi.evalRingHom factors l
local notation "Proj[" Y "]" => sheafExtendScalars ev Y

private theorem monotoneSucc : Monotone Nat.succ := fun _ _ h => Nat.succ_le_succ h

/-- At the chosen coefficient place, the rational coefficient prime is
associated to a positive power of a uniformizer. -/
theorem exists_harrisUniformizerExponent :
    ∃ (π : O) (e : ℕ), Irreducible π ∧ 0 < e ∧ Associated (harrisCoefficientPrime p : O) (π ^ e) := by
  have hne : (harrisCoefficientPrime p : O) ≠ 0 := by
    intro h
    apply harrisCoefficientPrime_ne_zero_completion p l
    simpa only [map_natCast, map_zero] using congrArg (algebraMap O Kλ) h
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne hπ
  have hpos : e ≠ 0 := by
    intro hz
    exact harrisCoefficientPrime_not_isUnit p l (he.isUnit_iff.mpr (by simp only [hz, pow_zero, isUnit_one]))
  exact ⟨π, e, hπ, Nat.pos_of_ne_zero hpos, he⟩

/-- Project the coefficient system to the chosen valuation ring and take the
uniformizer-power quotient at every positive exponent, indexed from zero. -/
def cmHarrisUniformizerReduction (π : O) (L : ℕᵒᵖ ⥤ ModuleSheaf X Rcoeff) :
    ℕᵒᵖ ⥤ ModuleSheaf X O :=
  monotoneSucc.functor.op ⋙ refinedPowerSystem π (L ⋙ Proj[X])

private theorem projectedPowerCokernel {L : ℕᵒᵖ ⥤ ModuleSheaf X Rcoeff} {m : ℕ}
    (hL : IsPowerCokernelSystem (m : Rcoeff) L id) :
    IsPowerCokernelSystem (m : O) (L ⋙ Proj[X]) id := by
  have : (sheafRestrictScalars ev X).Additive :=
    { map_add := by
        intros
        apply CategoryTheory.Sheaf.hom_ext
        apply NatTrans.ext
        funext U
        rfl }
  have : Proj[X].Additive := (sheafExtendRestrictScalarsAdj ev X).left_adjoint_additive
  exact IsPowerCokernelSystem.map Proj[X] (by
    intro k A
    simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Functor.map_nsmul, Proj[X].map_id]) hL

private theorem le_exponent_mul {e : ℕ} (he : 0 < e) (n : ℕ) : n ≤ e * n := by
  have h : 1 ≤ e := he
  simpa only [one_mul] using Nat.mul_le_mul_right n h

/-- Before shifting by one, the transitions of the projected uniformizer
reductions are the cokernels for the intermediate powers. -/
theorem cmHarrisUniformizerPowerCokernel {π : O} {L : ℕᵒᵖ ⥤ ModuleSheaf X Rcoeff}
    {m e : ℕ} (he : 0 < e) (hπ : Associated (m : O) (π ^ e))
    (hL : IsPowerCokernelSystem (m : Rcoeff) L id) :
    IsPowerCokernelSystem π (refinedPowerSystem π (L ⋙ Proj[X])) id :=
  refinedPowerSystem_isPowerCokernelSystem π _ (le_exponent_mul he)
    (IsPowerCokernelSystem.of_associated_pow hπ (projectedPowerCokernel l hL))

/-- The Harris λ-adic cohomology space can be computed from the projected
uniformizer-power coefficient system in every degree. -/
def cmHarrisUniformizerCohomologyIso {π : O} (L : ℕᵒᵖ ⥤ ModuleSheaf X Rcoeff)
    {m e : ℕ} (he : 0 < e) (hπ : Associated (m : O) (π ^ e))
    (hL : IsPowerCokernelSystem (m : Rcoeff) L id) (q : ℕ) :
    letI := harrisCoefficientComponentAlgebra K p l
    Kλ ⊗[Rcoeff] ↑(limit (L ⋙ cohomology X Rcoeff q)) ≃ₗ[Kλ]
      Kλ ⊗[O] ↑(limit (cmHarrisUniformizerReduction l π L ⋙ cohomology X O q)) := by
  classical
  letI := harrisCoefficientComponentAlgebra K p l
  letI : Algebra Rcoeff O := (ev).toAlgebra
  letI : IsScalarTower Rcoeff O Kλ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let H := cohomology X O q
  let Q := refinedPowerSystem π (L ⋙ Proj[X])
  let E := cohomologyFactorLimitIso factors l X L q
  let E' := refinedPowerLimitIso π (L ⋙ Proj[X])
    (show Monotone (e * ·) from fun _ _ h => Nat.mul_le_mul_left e h) (le_exponent_mul he)
    (IsPowerCokernelSystem.of_associated_pow hπ (projectedPowerCokernel l hL)) H
  have : monotoneSucc.functor.op.Initial := initial_of_le_reindex monotoneSucc Nat.le_succ
  let E'' : limit (Q ⋙ H) ≅ limit (cmHarrisUniformizerReduction l π L ⋙ H) :=
    (Functor.Initial.limitIso monotoneSucc.functor.op (Q ⋙ H)).symm ≪≫
      HasLimit.isoOfNatIso (Functor.associator monotoneSucc.functor.op Q H).symm
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange Rcoeff O Kλ Kλ _).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (.refl Kλ Kλ) (E ≪≫ E' ≪≫ E'').toLinearEquiv)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
