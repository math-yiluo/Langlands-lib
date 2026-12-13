import Langlands.BaseChange.CyclicSphericalRowTrace
import Langlands.BaseChange.CyclicJacquetCompactSliceComparison
import Langlands.BaseChange.CyclicInductionLieParahoricShift
import Langlands.Group.GL.OneBlockShape
import Langlands.Representation.Character.CornerTrace

/-! # Large Steinberg rows and homogeneous tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.CyclicSpherical

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory ValuativeRel
open PadicField.TopologicalData Unramified BushnellKutzko BushnellKutzko.SplitTypeJacquet
open CyclicSteinbergColumnTrace CyclicSteinbergRotationTrace CyclicSteinbergRectangularParameters
open Correspondence JacquetLanglands RankinSelberg RotationCosetTables TwistedVanDijk
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)
open CuspidalSupport.LeviAdmissibility (oneBlock)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false in
local notation "K" => F.Carrier

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "ϖ" => Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)

set_option hygiene false in
local notation "ζ" => Circle.toUnits (κ ϖ)

private theorem unit_test (m : ℕ) :
    parahoricOrderSliceTest (oneBlock (m + 1) (Nat.succ_pos m)) (1 : Kˣ) =
      TestFunction.subgroupIndicator (sphericalOpenSubgroup F m) (sphericalOpenSubgroup_isCompact F m) := by
  classical
  let C := oneBlock (m + 1) (Nat.succ_pos m)
  have he (i j : Fin (m + 1)) : blkOf C i = blkOf C j :=
    congrArg Fin.val (Subsingleton.elim (α := Fin 1) (blockIndex C i) (blockIndex C j))
  have hJ : J0 K (blkOf C) = standardMaximalCompact K (m + 1) := by
    have hK : standardMaximalCompact K (m + 1) = Kint K m := by
      apply SetLike.coe_injective
      exact (coe_sphericalOpenSubgroup F m).symm
    rw [hK]
    refine le_antisymm (J0_le_Kint _) ?_
    intro g hg
    obtain ⟨hg, hi⟩ := (mem_Kint_iff g).mp hg
    exact ⟨fun i j => ⟨hg i j, fun h => (ne_of_lt h (he j i)).elim⟩,
      fun i j => ⟨hi i j, fun h => (ne_of_lt h (he j i)).elim⟩⟩
  apply Hecke.TestFunction.ext
  intro x
  change parahoricOrderSliceTest C (1 : Kˣ) x = _
  rw [parahoricOrderSliceTest_apply, hJ, Subgroup.relIndex_self, Nat.cast_one,
    TestFunction.subgroupIndicator_apply, Set.indicator_apply, Units.val_one, map_one]
  refine if_congr ?_ rfl rfl
  rw [coe_sphericalOpenSubgroup, ← hJ]
  exact ⟨fun hx => (CyclicInductionLieParahoricShift.mem_J0_iff_inOrd x hx.2).mpr hx.1,
    fun hx => ⟨hx.1, CyclicRotationVanishing.valuation_det_of_mem_Kint (J0_le_Kint _ hx)⟩⟩

set_option maxHeartbeats 2500000 in
theorem rowData [MeasurableSpace K] [BorelSpace K] {π : 𝒪[K]} (hπ : Irreducible π)
    {m n r : ℕ} (h : m + 1 = r * n) (hn : 0 < n) (hr : 0 < r)
    (κ : Kˣ →* Circle) (μF : Measure K) [μF.IsAddHaarMeasure]
    (hμF : μF.real (𝒪[K] : Set K) = 1)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) :
    let P := centeredSteinbergProduct.{u,v} F h hn hr ζ
    ∃ hP : IsAdmissible P, m + 1 ≠ r → ∀ f : SphericalHeckeAlgebra F m,
      Character.distribution (sphericalHaar F m) P hP f.val = 0 := by
  classical
  have ho : (T).ord (ϖ : K) = 1 := ord_coe_of_irreducible F hπ
  have hord : FML.ord K (ϖ : K) = 1 := by
    change FML.ord K (π : K) = 1
    rw [FML.ord_of_ne_zero K (coe_uniformizer_ne_zero hπ)]
    exact_mod_cast ho
  have hϖ := PositiveSpherical.isUniformizingElement_of_ord_eq_one (π := ϖ) hord
  have hq : IsResidueCardinality (F := K) (Nat.card (T).ResidueField) := rfl
  obtain ⟨hP, A, _, hfix, _, htr⟩ := cyclicSteinbergOrderSliceAtRank.{u,v} F hπ h hn hr
    hϖ hq κ μF (sphericalHaar F m) hord hμF (spherical_mass F m) hker
  refine ⟨hP, fun hne f => ?_⟩
  let C := oneBlock (m + 1) (Nat.succ_pos m)
  have hnC : ¬ (∀ i, C.size i = r) := fun hc => hne (hc (0 : Fin 1))
  have hz := htr C 1
  rw [ite_eq_right (fun hs => hnC hs.1), unit_test] at hz
  have hk : J0 K (fun a : Fin (m + 1) => a.val / r) ≤ (sphericalOpenSubgroup F m).toSubgroup :=
    J0_le_Kint _
  have hbi := TestFunction.biInvariant_antitone hk hk
    (TestFunction.subgroupIndicator_mem (sphericalOpenSubgroup F m) (sphericalOpenSubgroup_isCompact F m))
  rw [CyclicSteinbergColumnTestAction.twistedDistribution_eq_of_fixed _ _ hP A hfix _ hbi,
    Character.distribution_subgroupIndicator, Measure.real, sphericalHaar_self] at hz
  refine Character.distribution_cornerTestFunction_of_finrank_eq_zero _ _ hP
    (sphericalOpenSubgroup F m) (sphericalOpenSubgroup_isCompact F m) ?_ f
  simpa using hz

set_option maxHeartbeats 1300000 in
theorem shift_trace {m : ℕ} {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear (m + 1) K) V) (hρ : IsAdmissible ρ)
    (s : ℝ) (hρ' : IsAdmissible (twist ((T).determinantPowerCharacter (m + 1) s) ρ))
    (f : SphericalHeckeAlgebra F m) (a : ℤ)
    (hf : ∀ x, matrixDeterminantOrder F m x ≠ a → f x = 0) :
    Character.distribution (sphericalHaar F m) _ hρ' f.val =
      (((((T).residueCardinality : ℝ) ^ (-a)) ^ s : ℝ) : ℂ) *
        Character.distribution (sphericalHaar F m) ρ hρ f.val := by
  let χ := (T).determinantPowerCharacter (m + 1) s
  have hloc := ParabolicConstantTerm.isLocallyConstant_of_isOpen_ker χ
    ((T).isOpen_ker_determinantPowerCharacter (m + 1) s)
  have he : Character.weightedTest χ hloc f.val =
      (((((T).residueCardinality : ℝ) ^ (-a)) ^ s : ℝ) : ℂ) • f.val := by
    apply Hecke.TestFunction.ext
    intro x
    change (χ x : ℂ) * f x = _ * f x
    by_cases hx : matrixDeterminantOrder F m x = a
    · change (realPowerCharacter (T).normalizedAbsUnits s (determinant x) : ℂ) * f x = _
      rw [coe_realPowerCharacter, (T).normalizedAbsUnits_coe,
        (T).normalizedAbs_of_ne_zero (determinant x).ne_zero, ← hx]
      rfl
    · rw [hf x hx, mul_zero, mul_zero]
  refine (Character.distribution_twist_weightedTest (sphericalHaar F m) ρ hρ χ hloc hρ' f.val).trans ?_
  rw [he]
  exact map_smul (Character.distribution (sphericalHaar F m) ρ hρ) _ f.val

set_option maxHeartbeats 2500000 in
/-- Ordinary trace after the determinant shift, on a fixed-order spherical test. -/
theorem shiftedRow [MeasurableSpace K] [BorelSpace K] {π : 𝒪[K]} (hπ : Irreducible π)
    {m n r : ℕ} (h : m + 1 = r * n) (hn : 0 < n) (hr : 0 < r)
    (κ : Kˣ →* Circle) (μF : Measure K) [μF.IsAddHaarMeasure]
    (hμF : μF.real (𝒪[K] : Set K) = 1)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) (s : ℝ) :
    let P := twist ((T).determinantPowerCharacter (m + 1) s)
      (centeredSteinbergProduct.{u,v} F h hn hr ζ)
    ∃ hP : IsAdmissible P, ∀ (f : SphericalHeckeAlgebra F m) (a : ℤ),
      (∀ x, matrixDeterminantOrder F m x ≠ a → f x = 0) →
      Character.distribution (sphericalHaar F m) P hP f.val =
        if m + 1 = r then (((((T).residueCardinality : ℝ) ^ (-a)) ^ s : ℝ) : ℂ) * rowEval F m f
        else 0 := by
  obtain ⟨hP, hz⟩ := rowData.{u,v} F hπ h hn hr κ μF hμF hker
  refine ⟨(isAdmissible_twist_iff _ _ ((T).isOpen_ker_determinantPowerCharacter (m + 1) s)).mpr hP,
    fun f a hf => ?_⟩
  refine (shift_trace F _ hP s _ f a hf).trans ?_
  split
  · rename_i he
    have hn' : n = 1 := Nat.eq_of_mul_eq_mul_left hr (by rw [← h, he, mul_one])
    subst n
    have ho : (T).ord (ϖ : K) = 1 := ord_coe_of_irreducible F hπ
    exact congrArg (_ * ·) (rowTrace_eval F h hr ζ
      (kappaUniformizerParameter F ϖ ho r hr κ hker).2.2.2 hP f)
  · rename_i he
    rw [hz he f, mul_zero]

end Langlands.BaseChange.CyclicSpherical
