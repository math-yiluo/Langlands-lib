import Langlands.BaseChange.RotationCosetTables
import Langlands.BaseChange.SteinbergParahoricRotationTrace
import Langlands.BaseChange.CyclicRotationVanishing
import Langlands.BushnellKutzko.IntertwiningAveraging
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.ParabolicHaar
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Twist.AdmissibilityProof

/-!
# Unramified twists of the Steinberg rotation-coset trace

For Haar measure giving the standard maximal compact volume one, the
index-weighted rotation test is the mass-one test of the same coset.
An unramified determinant twist multiplies the Steinberg trace at the
`k`-th rotation coset by the `k`-th power of the uniformizer value.
-/

noncomputable section

open MeasureTheory ValuativeRel
open scoped ENNReal

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.HarmonicAnalysis Langlands.JacquetLanglands
  Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet
  ParabolicConstantTerm RotationCosetTables

universe u v w

section Tests

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)
  [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)] in
private theorem Kint_eq_standardMaximalCompact :
    Kint F m = standardMaximalCompact F (m + 1) := by
  ext g
  rw [mem_Kint_iff, standardMaximalCompact, Langlands.GeneralLinearGroup.mem_integralSubgroup]
  simp only [Valuation.mem_integer_iff]

/-- In the Haar normalization `μ(K) = 1`, dividing by the parahoric's
volume is equivalent to multiplying by its index in `K`. -/
theorem normalizedRotationTest_eq_rotationCosetTest
    (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]
    (hμ : μ (standardMaximalCompact F (m + 1)) = 1)
    (B : BlockShape (m + 1)) (k : ℤ) :
    normalizedRotationTest hϖ B μ k = rotationCosetTest hϖ B k := by
  classical
  let J := J0 F (blkOf B)
  let K := standardMaximalCompact F (m + 1)
  have hJ : IsOpen (J : Set (GeneralLinear (m + 1) F)) :=
    isOpen_J0_blk hϖ B
  have hJK : J ≤ K := by
    change J ≤ standardMaximalCompact F (m + 1)
    rw [← Kint_eq_standardMaximalCompact]
    exact J0_le_Kint (blkOf B)
  have hvol : μ J = (J.relIndex K : ℝ≥0∞)⁻¹ :=
    HarishChandraSchwartz.measure_eq_inv_relIndex μ hJK
      hJ.measurableSet (relIndex_ne_zero_of_isCompact (isCompact_standardMaximalCompact F _) hJ)
      hμ
  have hcoe : ((μ J).toReal⁻¹ : ℝ) = (J.relIndex K : ℝ) := by
    rw [hvol, ENNReal.toReal_inv, inv_inv, ENNReal.toReal_natCast]
  ext x
  rw [normalizedRotationTest_apply, rotationCosetTest_apply, SubfieldOrbitalDescent.rotationCosetIndicator,
    blockRotation_succ, hcoe]
  split_ifs <;> simp [J, K]

variable (χ : Fˣ →* ℂˣ) (hχ : ∀ a : Fˣ, valuation F (a : F) = 1 → χ a = 1)

omit [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)] in
include hχ in
private theorem isOpen_ker_rotationDeterminantTwist :
    IsOpen (((χ.comp (determinant (n := m + 1))).ker : Subgroup (GeneralLinear (m + 1) F)) :
      Set (GeneralLinear (m + 1) F)) := by
  apply Subgroup.isOpen_mono
    (fun g hg => hχ (determinant g) (CyclicRotationVanishing.valuation_det_of_mem_Kint hg))
  rw [Kint_eq_standardMaximalCompact]
  exact isOpen_standardMaximalCompact F (m + 1)

variable [T2Space (GeneralLinear (m + 1) F)] [LocallyCompactSpace (GeneralLinear (m + 1) F)]
  [TotallyDisconnectedSpace (GeneralLinear (m + 1) F)]

include hχ in
/-- On a rotation-coset test, twisting an admissible representation by
an unramified determinant character scales the trace by the character
value on the rotation. -/
theorem distribution_twist_rotationCosetTest
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear (m + 1) F) V) (hρ : IsAdmissible ρ)
    (htw : IsAdmissible (twist (χ.comp determinant) ρ))
    (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]
    (B : BlockShape (m + 1)) (k : ℤ) :
    Character.distribution μ (twist (χ.comp determinant) ρ) htw (rotationCosetTest hϖ B k) =
      (χ (Units.mk0 (ϖ : F) (coe_uniformizer_ne_zero hϖ)) : ℂ) ^ k *
        Character.distribution μ ρ hρ (rotationCosetTest hϖ B k) := by
  classical
  let ψ := χ.comp (determinant (n := m + 1))
  let z := χ (Units.mk0 (ϖ : F) (coe_uniformizer_ne_zero hϖ))
  have hloc : IsLocallyConstant fun g : GeneralLinear (m + 1) F => (ψ g : ℂ) :=
    (isLocallyConstant_of_isOpen_character_ker ψ (isOpen_ker_rotationDeterminantTwist χ hχ)).comp
      (fun a : ℂˣ => (a : ℂ))
  have hrot : ψ (iwahoriRotation hϖ m) = z :=
    CyclicRotationVanishing.character_det_iwahoriRotation hϖ χ hχ
  have htest : Character.weightedTest ψ hloc (rotationCosetTest hϖ B k) =
      (z : ℂ) ^ k • rotationCosetTest hϖ B k := by
    ext x
    change (ψ x : ℂ) * rotationCosetTest hϖ B k x =
      (z : ℂ) ^ k * rotationCosetTest hϖ B k x
    rw [rotationCosetTest_apply, blockRotation_succ]
    by_cases hx : (iwahoriRotation hϖ m ^ k)⁻¹ * x ∈ J0 F (blkOf B)
    · have hJ : ψ ((iwahoriRotation hϖ m ^ k)⁻¹ * x) = 1 :=
        hχ _ (CyclicRotationVanishing.valuation_det_of_mem_Kint (J0_le_Kint (blkOf B) hx))
      have hval : ψ x = z ^ k := calc
        ψ x = ψ (iwahoriRotation hϖ m ^ k * ((iwahoriRotation hϖ m ^ k)⁻¹ * x)) := by
          rw [mul_inv_cancel_left]
        _ = z ^ k := by rw [map_mul, map_zpow, hrot, hJ, mul_one]
      rw [ite_eq_left hx, hval, Units.val_zpow_eq_zpow_val]
    · simp [hx]
  rw [Character.distribution_twist_weightedTest μ ρ hρ ψ hloc htw, htest, map_smul, smul_eq_mul]

end Tests

open Classical in
/-- The Steinberg trace on the index-weighted test in any positive
rank over a p-adic field, with an unramified determinant twist. -/
def SteinbergRotationCosetTwistStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData) (N : ℕ), 0 < N →
    letI := T.topology
    letI := T.valuativeRel
    haveI := T.localField
    haveI := T.generalLinearT2Space N
    haveI := T.generalLinearLocallyCompactSpace N
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier N
    letI : MeasurableSpace (GeneralLinear N F.Carrier) := borel _
    haveI : BorelSpace (GeneralLinear N F.Carrier) := ⟨rfl⟩
    ∃ (St : SmoothRep.{0, u, max u v} ℂ (GeneralLinear N F.Carrier))
      (hSt : IsSquareIntegrable St.representation),
      St.representation.IsIrreducible ∧
      (∀ g, IsRegularElliptic g →
        HasCharacterValue St.representation hSt.isAdmissible g ((-1 : ℂ) ^ (N - 1))) ∧
      ∀ (ϖ : 𝒪[F.Carrier]) (hϖ : Irreducible ϖ) (χ : F.Carrierˣ →* ℂˣ),
        (∀ a : F.Carrierˣ, valuation F.Carrier (a : F.Carrier) = 1 → χ a = 1) →
        ∃ htw : IsAdmissible (twist (χ.comp determinant) St.representation),
          ∀ (μ : Measure (GeneralLinear N F.Carrier)) [μ.IsHaarMeasure],
            μ (standardMaximalCompact F.Carrier N) = 1 →
            ∀ (B : BlockShape N) (k : ℤ),
              Character.distribution μ (twist (χ.comp determinant) St.representation) htw
                (rotationCosetTest hϖ B k) =
                if B = BlockShape.singletons N then
                  (χ (Units.mk0 (ϖ : F.Carrier) (coe_uniformizer_ne_zero hϖ)) : ℂ) ^ k *
                    (-1 : ℂ) ^ (((N - 1 : ℕ) : ℤ) * k) else 0

theorem steinbergRotationCosetTwist : SteinbergRotationCosetTwistStatement.{u, v} := by
  classical
  intro p _ F T N hN
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearT2Space (m + 1)
  let := T.generalLinearLocallyCompactSpace (m + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier (m + 1)
  let : MeasurableSpace (GeneralLinear (m + 1) F.Carrier) := borel _
  let : BorelSpace (GeneralLinear (m + 1) F.Carrier) := ⟨rfl⟩
  obtain ⟨St, hSt, hirr, hchar, htrace⟩ := steinbergParahoricRotationTrace.{u, v} p F T m
  refine ⟨St, hSt, hirr, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel] using hchar
  intro ϖ hϖ χ hχ
  have htw : IsAdmissible (twist (χ.comp determinant) St.representation) :=
    (isAdmissible_twist_iff _ _ (isOpen_ker_rotationDeterminantTwist χ hχ)).mpr hSt.isAdmissible
  refine ⟨htw, ?_⟩
  intro μ _ hμ B k
  rw [distribution_twist_rotationCosetTest hϖ χ hχ St.representation hSt.isAdmissible htw,
    ← normalizedRotationTest_eq_rotationCosetTest hϖ μ hμ, htrace ϖ hϖ μ B k, Nat.add_sub_cancel]
  split_ifs <;> simp

end Langlands.BaseChange
