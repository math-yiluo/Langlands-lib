import Langlands.BaseChange.SphericalNormalizedConstantTerm

/-! # The constant term of the spherical unit -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.BaseChange

open Correspondence GeneralLinear RankinSelberg Unramified TwistedVanDijk HarmonicAnalysis

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  integralGL_compactSpace integralGL_secondCountable

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- In the Haar normalization of the spherical algebra, the unit is
the characteristic function of the integral subgroup. -/
theorem sphericalHecke_one_apply (t : ℕ) (x : GeneralLinear (t + 1) F.Carrier) :
    (1 : SphericalHeckeAlgebra F t) x =
      (integralGL F.Carrier (t + 1) : Set (GeneralLinear (t + 1) F.Carrier)).indicator
        (fun _ => (1 : ℂ)) x := by
  rw [Hecke.HeckeAlgebra.Corner.one_apply, sphericalHaar_real_self, Complex.ofReal_one, inv_one, one_mul]
  exact congrArg (fun S : Subgroup (GeneralLinear (t + 1) F.Carrier) =>
    (S : Set _).indicator (fun _ => (1 : ℂ)) x) (sphericalOpenSubgroup_eq_integralGL F t)

variable {k t : ℕ} {m : Fin k → ℕ} (h : ∑ i, (m i + 1) = t + 1)

local notation "B" => succBlockShape m h
local notation "T" => PadicField.canonicalTopologicalData F
local notation "G" => GeneralLinear (t + 1) F.Carrier
local notation "M" => BlockShape.Levi (succBlockShape m h) F.Carrier
local notation "U" => BlockShape.unipotentSubgroup (succBlockShape m h) F.Carrier
local notation "K" => integralGL F.Carrier (t + 1)

/-- The normalized parabolic constant term of the spherical unit is the
characteristic function of the product of the integral subgroups on the Levi. -/
def SphericalUnitConstantTermStatement : Prop :=
  ∀ y : M, normalizedParabolicConstantTerm F.Carrier B
      (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F t) (sphericalOpenSubgroup F t)
        (sphericalOpenSubgroup_isCompact F t) 1).val y =
    (leviIntegralCompacts F.Carrier B : Set M).indicator (fun _ => (1 : ℂ)) y

set_option maxHeartbeats 1500000 in
theorem sphericalUnitConstantTerm : SphericalUnitConstantTermStatement F h := by
  classical
  intro y
  rw [sphericalNormalizedConstantTerm F h (1 : SphericalHeckeAlgebra F t) y,
    Set.indicator_apply, coe_leviIntegralCompacts, Set.mem_ofPred]
  by_cases hy : ∀ i, y i ∈ integralGL F.Carrier ((B).size i)
  · have hs (i : Fin k) : y i ∈ sphericalOpenSubgroup F (m i) := by
      change y i ∈ (sphericalOpenSubgroup F (m i)).toSubgroup
      rw [sphericalOpenSubgroup_eq_integralGL]
      exact hy i
    have hNorm : y ∈ (T).normOneLevi B :=
      ((T).mem_normOneLevi _ _).mpr fun i => determinantNorm_eq_one_of_mem_spherical F (hs i)
    have hHalf : (T).leviHalfModulus B y = 1 :=
      ((T).leviHalfModulus_eq_one _ _).mpr ((T).normOneLevi_le_ker_leviModulus _ hNorm)
    let C : Set U := {u | (u : G) ∈ K}
    have hMeas : MeasurableSet C :=
      ((isOpen_standardMaximalCompact F.Carrier (t + 1)).preimage continuous_subtype_val).measurableSet
    have hTest (u : U) : (1 : SphericalHeckeAlgebra F t) (parabolicProduct B (y, u)).val =
        C.indicator (fun _ => (1 : ℂ)) u := by
      rw [sphericalHecke_one_apply, coe_parabolicProduct, Set.indicator_apply, SetLike.mem_coe,
        leviEmbedding_mul_mem_integralGL_iff B y u]
      simp [hy, C, Set.indicator_apply]
    have hVol : orbitalDescentRadicalHaar (E := F.Carrier) B C = 1 := orbitalDescentRadicalHaar_integral B
    simp_rw [hTest]
    rw [ite_eq_left hy, hHalf, integral_indicator hMeas, setIntegral_const, measureReal_def, hVol]
    simp
  · have hTest (u : U) : (1 : SphericalHeckeAlgebra F t) (parabolicProduct B (y, u)).val = 0 := by
      rw [sphericalHecke_one_apply, coe_parabolicProduct, Set.indicator_apply, SetLike.mem_coe,
        leviEmbedding_mul_mem_integralGL_iff B y u]
      exact ite_eq_right (fun hIntegral => hy hIntegral.1)
    simp only [hTest, integral_zero, mul_zero, ite_eq_right hy]

end Langlands.BaseChange
