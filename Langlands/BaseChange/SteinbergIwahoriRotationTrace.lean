import Langlands.BaseChange.IwahoriRotationElliptic
import Langlands.BaseChange.SubfieldOrbitalDescent
import Langlands.HarmonicAnalysis.Distribution.Haar
import Langlands.JacquetLanglands.LocalValueComparison
import Langlands.JacquetLanglands.TransferInputs.SteinbergEllipticCharacterProof
import Langlands.Representation.Hecke.NormalQuotientBalance

/-! # The Steinberg trace of the basic Iwahori rotation -/

noncomputable section

open Matrix MeasureTheory ValuativeRel Langlands.GeneralLinear Langlands.Hecke
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

open SubfieldOrbitalDescent

universe u v

section Tests

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

/-- The parahoric of a block shape as an open subgroup. -/
def rotationParahoric (B : BlockShape (m + 1)) : OpenSubgroup (GeneralLinear (m + 1) F) :=
  ⟨J0 F (blkOf B), isOpen_J0 hπ B⟩

theorem isCompact_rotationParahoric (B : BlockShape (m + 1)) :
    IsCompact (rotationParahoric hπ B : Set (GeneralLinear (m + 1) F)) :=
  isCompact_J0 hπ B

variable [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]

/-- The characteristic function of the rotation coset divided by the measure
of its parahoric. -/
def normalizedRotationTest (B : BlockShape (m + 1))
    (μ : Measure (GeneralLinear (m + 1) F)) (k : ℤ) : SchwartzBruhat (GeneralLinear (m + 1) F) :=
  TestFunction.leftTranslate (iwahoriRotation hπ m ^ k)
    (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ
      (rotationParahoric hπ B) (isCompact_rotationParahoric hπ B)))

omit [BorelSpace (GeneralLinear (m + 1) F)] in
theorem normalizedRotationTest_apply (B : BlockShape (m + 1))
    (μ : Measure (GeneralLinear (m + 1) F)) (k : ℤ) (x : GeneralLinear (m + 1) F) :
    normalizedRotationTest hπ B μ k x =
      ((μ (J0 F (blkOf B))).toReal⁻¹ : ℝ) * rotationCosetIndicator hπ B k x := by
  classical
  change ((μ (J0 F (blkOf B))).toReal : ℂ)⁻¹ *
      (J0 F (blkOf B) : Set (GeneralLinear (m + 1) F)).indicator (fun _ => (1 : ℂ))
        ((iwahoriRotation hπ m ^ k)⁻¹ * x) = _
  rw [← Complex.ofReal_inv]
  rfl

/-- Left translation preserves the total mass of a normalized indicator. -/
theorem integral_normalizedRotationTest (B : BlockShape (m + 1))
    (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure] (k : ℤ) :
    (∫ x, normalizedRotationTest hπ B μ k x ∂μ) = 1 := by
  let := LocalFieldTopology.generalLinear_nonarchimedean F (m + 1)
  let e := HeckeAlgebra.normalizedIndicator μ (rotationParahoric hπ B) (isCompact_rotationParahoric hπ B)
  change (∫ x, e ((iwahoriRotation hπ m ^ k)⁻¹ * x) ∂μ) = 1
  rw [integral_mul_left_eq_self]
  exact Homomorphism.integral_normalizedIndicator μ _ _

end Tests

/-- The Steinberg representation with its elliptic character normalization
has trace `(-1)^m` on the mass-one test of the basic rotation coset in rank
`m + 1`. -/
def SteinbergIwahoriRotationTraceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (m : ℕ),
    haveI := generalLinear_t2Space F (m + 1)
    haveI := generalLinear_locallyCompactSpace F (m + 1)
    haveI := generalLinear_totallyDisconnectedSpace F (m + 1)
    letI : MeasurableSpace (GeneralLinear (m + 1) F) := borel _
    haveI : BorelSpace (GeneralLinear (m + 1) F) := ⟨rfl⟩
    ∃ (St : SmoothRep.{0, u, v} ℂ (GeneralLinear (m + 1) F))
      (hSt : IsSquareIntegrable St.representation),
      St.representation.IsIrreducible ∧
      (∀ g, IsRegularElliptic g →
        HasCharacterValue St.representation hSt.isAdmissible g ((-1 : ℂ) ^ m)) ∧
      ∀ (π : 𝒪[F]) (hπ : Irreducible π) (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure],
        Character.distribution μ St.representation hSt.isAdmissible
          (normalizedRotationTest hπ (BlockShape.singletons (m + 1)) μ 1) = (-1 : ℂ) ^ m

/-- Integrate the constant elliptic character value on the rotation coset. -/
theorem steinbergIwahoriRotationTrace : SteinbergIwahoriRotationTraceStatement.{u, v} := by
  intro F _ _ _ _ _ m
  let := generalLinear_t2Space F (m + 1)
  let := generalLinear_locallyCompactSpace F (m + 1)
  let := generalLinear_totallyDisconnectedSpace F (m + 1)
  let : MeasurableSpace (GeneralLinear (m + 1) F) := borel _
  let : BorelSpace (GeneralLinear (m + 1) F) := ⟨rfl⟩
  obtain ⟨St, hSt, hirr, hchar⟩ := steinbergEllipticCharacter.{u, v} F (m + 1) (Nat.succ_pos m)
  simp only [Nat.add_sub_cancel] at hchar
  refine ⟨St, hSt, hirr, hchar, ?_⟩
  intro π hπ μ _
  let B := BlockShape.singletons (m + 1)
  let f := normalizedRotationTest hπ B μ 1
  let c : ℂ := (-1) ^ m
  let Θ := Character.distribution μ St.representation hSt.isAdmissible
  have htrace : Θ f = (c • Distribution.ofMeasure μ) f := by
    apply eq_of_hasLocalValue_of_support μ _ _ f
    intro x hx
    let j := (iwahoriRotation hπ m)⁻¹ * x
    have hj : j ∈ J0 F (blkOf B) := by
      classical
      by_contra h
      apply hx
      rw [normalizedRotationTest_apply, rotationCosetIndicator, zpow_one, ite_eq_right h, mul_zero]
    obtain ⟨_, _, _, hell⟩ := iwahoriRotationElliptic F π hπ m j hj
    have hell' : IsRegularElliptic x := by simpa only [j, mul_inv_cancel_left] using hell
    exact ⟨c, hchar x hell' μ, Set.univ, isOpen_univ, Set.mem_univ _,
      fun φ _ => rfl⟩
  change Θ f = c * ∫ x, f x ∂μ at htrace
  rw [integral_normalizedRotationTest, mul_one] at htrace
  exact htrace

end Langlands.BaseChange
