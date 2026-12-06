import Langlands.Shimura.Unitary.HarrisUnitaryDefiniteCoefficient
import Langlands.Shimura.Unitary.HarrisUnitaryLocalProductTest

/-! # The real-place tests of a Harris coefficient system -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Archimedean
open Langlands.Shimura.ClozelRealPlace
open scoped CompactlySupported InnerProductSpace TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

attribute [local instance] complexGroup_borelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

set_option hygiene false in
local notation "G₀" => (harrisArchimedeanInvolution n I d).unitary
set_option hygiene false in
local notation "G₁" => (noncompactInvolution n).unitary
set_option hygiene false in
local notation "D" => (compactInvolution n).unitary
set_option hygiene false in
local notation "J" => {i : I // i ≠ d}
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n d

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  {ξK : Representation ℂ G₀ W} {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- Local test pairs for the multiplicity space at the distinguished coordinate and the
irreducible tensor factors of the same compact coefficient type at all definite coordinates. -/
structure HarrisClozelArchimedeanTests (κ : I → Fin n → ℤ)
    (hξ : IsHarrisUnitaryDifferential ξK ξ) (μG : I → Measure (ComplexGroup n))
    (μU : Measure G₁) (ν : J → Measure D) where
  atom : Subrepresentation (harrisFactorComplementRep ξK)
  isAtom : IsAtom atom
  definiteRep : J → FDRep ℂ D
  tensorEquiv : (⨂[ℂ] i, (definiteRep i : Type)) ≃ₗ[ℂ] atom.toSubmodule
  intertwines : ∀ c : Kc, tensorEquiv.conj
    (PiTensorProduct.map fun i => (definiteRep i).ρ (harrisCompactCoordinates c i)) =
      atom.toRepresentation c
  twistedAtDistinguished : C_c(ComplexGroup n, ℂ)
  unitaryAtDistinguished : C_c(G₁, ℂ)
  distinguishedPair : IsNoncompactPlaceTestPair (κ d) (harrisFactorMultiplicityK atom)
    (harrisFactorMultiplicityLie atom hξ) (μG d) μU twistedAtDistinguished unitaryAtDistinguished
  twistedAtDefinite : J → C_c(ComplexGroup n, ℂ)
  definitePair : ∀ i : J,
    IsTestFunction (fun g : ComplexGroup n => (g : MatrixAlgebra n)) (twistedAtDefinite i) ∧
    IsBiFinite D (twistedAtDefinite i) ∧
    HasTwistedTracesOfWeight (compactInvolution n) (μG i) (baseChangeWeight (κ i))
      (twistedAtDefinite i) ∧
    IsAssociated (compactInvolution n) (μG i) (ν i) (twistedAtDefinite i)
      (fun u => (definiteRep i).character u / ((ν i Set.univ).toReal : ℂ))

private def compactlySupportedTest {X : Type*} [TopologicalSpace X]
    {coord : X → MatrixAlgebra n} (hcoord : Continuous coord)
    {f : X → ℂ} (hf : IsTestFunction coord f) : C_c(X, ℂ) where
  toFun := f
  continuous_toFun := by
    obtain ⟨F, hF, h⟩ := hf.2
    exact (hF.continuous.comp (continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_apply ()).comp hcoord)))).congr (fun x => (h x).symm)
  hasCompactSupport' := hf.1

variable [FiniteDimensional ℂ W]

set_option maxHeartbeats 600000 in
/-- The two real-place inputs give local tests for every strictly decreasing coordinate
weight of a single irreducible coefficient system. -/
theorem exists_harrisClozelArchimedeanTests (hreal : HarrisClozelRealPlaceInputs)
    (hn : 1 ≤ n) {κ : I → Fin n → ℤ} (hκreg : ∀ i, StrictAnti (κ i))
    (hξ : IsHarrisUnitaryDifferential ξK ξ) (hirr : IsIrreducibleLieRepresentation ξ)
    (hκ : IsHarrisUnitaryHighestWeight ξ κ)
    (μG : I → Measure (ComplexGroup n)) (μU : Measure G₁) (ν : J → Measure D)
    [∀ i, (μG i).IsHaarMeasure] [μU.IsHaarMeasure] [∀ i, (ν i).IsHaarMeasure] :
    Nonempty (HarrisClozelArchimedeanTests κ hξ μG μU ν) := by
  let : Nontrivial W := by
    obtain ⟨w, hw, _, _⟩ := hκ
    exact ⟨⟨w, 0, hw⟩⟩
  obtain ⟨M, hM⟩ := harrisFactor_exists_isAtom ξK
  obtain ⟨τ, hτ, T, hT⟩ := exists_harrisCompactTensorEquiv M hM
  obtain ⟨φ, f, hpair⟩ :=
    NoncompactPlacePair.exists_testPair_harrisFactorMultiplicity (M := M) hξ hirr hM
      (hreal n).1 hn (hκreg d) hκ (μG d) μU
  have hex (i : J) : ∃ ψ : ComplexGroup n → ℂ,
      IsTestFunction (fun g : ComplexGroup n => (g : MatrixAlgebra n)) ψ ∧
      IsBiFinite D ψ ∧
      HasTwistedTracesOfWeight (compactInvolution n) (μG i) (baseChangeWeight (κ i)) ψ ∧
      IsAssociated (compactInvolution n) (μG i) (ν i) ψ
        (fun u => (τ i).character u / ((ν i Set.univ).toReal : ℂ)) := by
    obtain ⟨η, hη, hwt, hdiff⟩ := exists_harrisDefiniteCoefficient M hξ hirr hM hκ hτ hT i
    exact (hreal n).2 hn (κ i) (hκreg i) (τ i : Type) (τ i).ρ η inferInstance
      hη hwt hdiff (μG i) (ν i) inferInstance inferInstance
  choose ψ hψ using hex
  exact ⟨{
    atom := M
    isAtom := hM
    definiteRep := τ
    tensorEquiv := T
    intertwines := hT
    twistedAtDistinguished := compactlySupportedTest Units.continuous_val hpair.1
    unitaryAtDistinguished :=
      compactlySupportedTest (Units.continuous_val.comp continuous_subtype_val) hpair.2.2.1
    distinguishedPair := hpair
    twistedAtDefinite i := compactlySupportedTest Units.continuous_val (hψ i).1
    definitePair := hψ
  }⟩

variable {κ : I → Fin n → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
  {μG : I → Measure (ComplexGroup n)} {μU : Measure G₁} {ν : J → Measure D}
  [BorelSpace D] [MeasurableSpace Kc] [BorelSpace Kc] [∀ i, (ν i).IsHaarMeasure]

/-- The real unitary test formed with the local Haar measures in the test pairs. -/
def HarrisClozelArchimedeanTests.unitaryTest
    (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν) : C_c(G₀, ℂ) :=
  harrisUnitaryLocalProductTest ν tests.atom hξ tests.unitaryAtDistinguished

/-- The assembled test evaluates to the product of the associated unitary tests. -/
theorem HarrisClozelArchimedeanTests.unitaryTest_apply_product
    (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν) (a : G₁) (c : Kc) :
    tests.unitaryTest (harrisUnitaryProductEquiv (a, c)) =
      tests.unitaryAtDistinguished a * ∏ i,
        (tests.definiteRep i).character (harrisCompactCoordinates c i) /
          ((ν i Set.univ).toReal : ℂ) :=
  harrisUnitaryLocalProductTest_apply_product ν tests.atom hξ tests.unitaryAtDistinguished
    (fun i => (tests.definiteRep i).ρ) tests.tensorEquiv tests.intertwines a c

variable [MeasurableSpace G₀] [BorelSpace G₀] [μU.IsHaarMeasure]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {σ : G₀ →* E →L[ℂ] E}

set_option hygiene false in
local notation "V" => (harrisUnitaryFinite σ).toSubmodule

set_option maxHeartbeats 650000 in
/-- A nonzero trace of the assembled unitary test forces nonzero relative cohomology in
degree at most `2 * (n - 1)`, given the differentiated action on the compact-finite vectors. -/
theorem HarrisClozelArchimedeanTests.exists_nontrivial_cohomology_of_hasTrace
    (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν)
    (hirrξ : IsIrreducibleLieRepresentation ξ)
    (hσ : IsContinuousRepresentation σ)
    (hu : ∀ (g : G₀) v w, ⟪σ g v, σ g w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hirr : IsTopologicallyIrreducible σ)
    (πV : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hGK : (harrisUnitaryPair n I d).IsGKModule (harrisUnitaryFinite σ).toRepresentation πV)
    (hd : ∀ (c : ℝ → G₀) (X : HarrisUnitaryLieAlgebra n I),
      IsHarrisUnitaryTangent c X → ∀ v : V,
        HasDerivAt (fun t => σ (c t) (v : E)) (πV X v : E) 0)
    {t : ℂ} (ht : HasTrace σ (harrisUnitaryProductHaar μU (harrisCompactPlaceHaar ν))
      tests.unitaryTest 1 t) (ht₀ : t ≠ 0) :
    ∃ i ≤ 2 * (n - 1), Nontrivial
      (harrisUnitaryTensorCohomology (harrisUnitaryFinite σ).toRepresentation πV ξK ξ i) := by
  let := isHaarMeasure_harrisCompactPlaceProbabilityHaar ν
  let := isProbabilityMeasure_harrisCompactPlaceProbabilityHaar ν
  let := isInvInvariant_harrisCompactPlaceProbabilityHaar ν
  have ht' := (hasTrace_harrisUnitaryLocalProductTest_iff ν tests.atom hξ
    tests.unitaryAtDistinguished μU σ).mp ht
  exact exists_nontrivial_harrisUnitaryTensorCohomology_of_hasTrace_productTest
    tests.atom (harrisCompactPlaceProbabilityHaar ν) μU hσ hu hirr πV hGK hd hξ hirrξ
    tests.isAtom tests.unitaryAtDistinguished tests.distinguishedPair ht' ht₀

end Langlands.Shimura
