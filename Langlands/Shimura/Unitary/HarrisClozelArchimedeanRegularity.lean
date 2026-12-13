import Langlands.Shimura.Unitary.HarrisClozelChartTest
import Langlands.Shimura.Unitary.HarrisClozelArchimedeanTests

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


open HarrisClozel
open scoped Manifold ContDiff CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace HarrisClozelArchimedeanTests

variable {κ : I → Fin n → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
  {μG : I → Measure (ComplexGroup n)} {μU : Measure G₁} {ν : J → Measure D}
  (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν)

/-- The twisted test at any coordinate of the coefficient system. -/
def twistedTest (i : I) : C_c(ComplexGroup n, ℂ) :=
  if h : i = d then tests.twistedAtDistinguished else tests.twistedAtDefinite ⟨i, h⟩

@[simp] theorem twistedTest_distinguished : tests.twistedTest d = tests.twistedAtDistinguished :=
  dite_eq_left rfl

theorem twistedTest_of_ne {i : I} (hi : i ≠ d) :
    tests.twistedTest i = tests.twistedAtDefinite ⟨i, hi⟩ := dite_eq_right hi

theorem isRealChartTest_twistedTest (i : I) : IsRealChartTest (tests.twistedTest i) := by
  refine isRealChartTest_of_matrix (MonoidHom.id (ComplexGroup n)) continuous_id ?_
  by_cases hi : i = d
  · subst i
    rw [twistedTest_distinguished]
    exact tests.distinguishedPair.1
  · rw [twistedTest_of_ne _ hi]
    exact (tests.definitePair ⟨i, hi⟩).1

theorem isRealChartTest_distinguished : IsRealChartTest tests.unitaryAtDistinguished :=
  isRealChartTest_of_matrix (noncompactInvolution n).unitary.subtype continuous_subtype_val
    tests.distinguishedPair.2.2.1

variable [FiniteDimensional ℂ W]

/-- Smoothness for the full complementary character uses continuity of the
matrix coefficients of the complementary subrepresentation. -/
theorem isRealChartTest_complement : IsRealChartTest tests.atom.toRepresentation.character := by
  let : CompactSpace Kc := compactSpace_harrisFactorComplement
  have h := isRealChartTest_character tests.atom.toRepresentation
    (fun w l => hξ.continuous_complementMatrixCoefficient tests.atom l w) 1
  simp only [div_one] at h
  exact h

variable [MeasurableSpace Kc]

/-- The assembled real test appearing in the cohomology criterion pulls back
smoothly through continuous homomorphisms from archimedean reductive groups. -/
theorem isRealChartTest_unitaryTest : IsRealChartTest tests.unitaryTest := by
  refine ⟨tests.unitaryTest.continuous, tests.unitaryTest.hasCompactSupport, ?_⟩
  intro F _ _ G _ _ hG ρ hρ
  let e := harrisUnitaryProductEquiv (n := n) (I := I) (d := d)
  let r := e.symm.toMonoidHom.comp ρ
  have hr : Continuous r := e.symm.continuous.comp hρ
  have ha := tests.isRealChartTest_distinguished.2.2 F G hG
    ((MonoidHom.fst G₁ Kc).comp r) (continuous_fst.comp hr)
  have hb := tests.isRealChartTest_complement.2.2 F G hG
    ((MonoidHom.snd G₁ Kc).comp r) (continuous_snd.comp hr)
  let z : ℂ := ((harrisCompactPlaceHaar ν Set.univ)⁻¹).toReal
  have hx (x) : tests.unitaryTest (ρ x) = z *
      (tests.unitaryAtDistinguished (r x).1 * tests.atom.toRepresentation.character (r x).2) := by
    have he : ρ x = e (r x) := (e.apply_symm_apply _).symm
    rw [he]
    change z * harrisUnitaryCoefficientProductTest tests.atom hξ tests.unitaryAtDistinguished
      (harrisUnitaryProductEquiv (r x)) = _
    rw [harrisUnitaryCoefficientProductTest_apply_product]
  rw [funext hx]
  intro V _ _ M _ _ p hp
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff
  exact contMDiff_const.mul ((ha V M p hp).mul (hb V M p hp))

end HarrisClozelArchimedeanTests
end Langlands.Shimura
