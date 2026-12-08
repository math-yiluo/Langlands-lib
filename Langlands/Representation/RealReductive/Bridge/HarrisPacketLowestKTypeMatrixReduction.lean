import Langlands.Representation.RealReductive.Bridge.HarrisMatrixCompactHighestWeight
import Langlands.Shimura.PEL.HarrisPacketSummandMatrix
import Langlands.Shimura.PEL.HarrisPacketSummandUnitaryInfinitesimalCharacter
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientEligibleType

/-! # Reduction of the Harris lowest compact type to the matrix realization -/

noncomputable section

open Algebra NumberField Module MeasureTheory UniversalEnvelopingAlgebra
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.FiniteVectors
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

open scoped BigOperators in
/-- The matrix assertion from which the lowest compact type for a Harris packet summand
is obtained. The coefficient module and the Hilbert space have independent universes. -/
def HarrisMatrixDiscreteSeriesLowestKTypeStatement (n : ℕ) {I : Type u}
    [Fintype I] [DecidableEq I] (d : I) : Prop :=
  ∀ (R : HarrisMatrixRealRepresentation.{u,h} n I d)
    (μ : Measure (HarrisUnitaryGroup n I d)), μ.IsHaarMeasure →
    IsHarrisMatrixDiscreteSeries n I d R.action μ →
    ∀ {V : Type a} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V),
      HasCommonInfinitesimalCharacter ξ R.lie →
      ∃ c : I → Fin n → ℤ, (∀ i, Function.Injective (c i)) ∧
        ∀ (v : V) (ν : I → Fin n → ℂ),
          Kostant.IsProductHighestWeightVectorFor (n := fun _ => n)
            ξ (fun i j => (c i j : ℝ)) ν v →
          finrank ℂ (harrisMatrixCompactHighestWeightSpace R.lie d c
            (fun i j => ν i j + harrisPositiveNoncompactRootSum d c i j)) = 1 ∧
          ∀ (wt : I → Fin n → ℂ)
            (x : (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R.action)).toSubmodule),
            x ≠ 0 → x ∈ harrisMatrixCompactHighestWeightSpace R.lie d c wt →
            ∃ N : I → Fin n → Fin n → ℕ, (∀ i p q, c i p ≤ c i q → N i p q = 0) ∧
              ∀ i j, wt i j = ν i j + harrisPositiveNoncompactRootSum d c i j +
                ∑ p, ∑ q, (N i p q : ℂ) * ((if j = p then 1 else 0) - (if j = q then 1 else 0))

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (coeff : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "𝔲" => HarrisUnitaryLieAlgebra n I
local notation "𝔤" => D.complexLieAlgebra
local notation "j" => (harrisPacketUnitaryPairInclusion D C).lieHom
local notation "V" => Module.Dual ℂ (ℂ ⊗[L] W)
local notation "ξ" => (contragredientLie (D.coefficientLie coeff)).comp j

local instance : Fintype I := Fintype.ofFinite I

/-- A lowest compact type theorem for the matrix realization gives the Harris summand
statement by transport along the compact-finite Lie equivalence. -/
theorem harrisDiscreteSeriesLowestKType_of_matrix
    (hMatrix : HarrisMatrixDiscreteSeriesLowestKTypeStatement.{u,a,h} n d) :
    HarrisDiscreteSeriesLowestKTypeStatement.{u,v,w,a,h} D C coeff := by
  intro hcoeff χ _ μ hμ P hP S hK hL hirr
  let _ : μ.IsHaarMeasure := hμ
  let _ : Nontrivial V := nontrivial_coefficientDual_of_isIrreducibleCoefficient D coeff hcoeff
  let R := harrisPacketSummandMatrix P hP.1.1 hP.2.1 S hK hL hirr
  let e := harrisPacketSummandMatrixFiniteEquiv P hP.1.1 hP.2.1 S hK hL hirr
  let π := (restrictLieAction P.lie S hL).comp j
  have he (X : 𝔲) (x) : e (R.lie X x) = π X (e x) :=
    harrisPacketSummandMatrixFiniteEquiv_lie P hP.1.1 hP.2.1 S hK hL hirr X x
  obtain ⟨ω, hω, hR⟩ := harrisPacketSummandMatrix_discreteSeries P hP.1.1 hP.2.1 S hK hL hirr μ hP.1.2
  obtain ⟨δ, hδ, hchar⟩ := harrisPacketSummandUnitaryDualInfinitesimalCharacter D C coeff P S hL hP.2.2
  have hδeq : δ = ξ := LieHom.ext hδ
  subst δ
  have hχ : HasCommonInfinitesimalCharacter ξ R.lie := by
    intro z
    obtain ⟨b, hb, hπ⟩ := hchar z
    refine ⟨b, hb, LinearMap.ext fun x => e.injective ?_⟩
    calc
      e (lift ℂ R.lie z.val x) = lift ℂ π z.val (e x) :=
        lift_intertwines R.lie π e.toLinearMap he z.val x
      _ = (b • 1 : Module.End ℂ _) (e x) := LinearMap.congr_fun hπ (e x)
      _ = e ((b • 1 : Module.End ℂ _) x) := by
        simp only [LinearMap.smul_apply, Module.End.one_apply, e.map_smul]
  obtain ⟨c, hc, hlow⟩ := hMatrix R ω hω hR ξ hχ
  have hmem (wt : I → Fin n → ℂ) (x) :
      x ∈ harrisMatrixCompactHighestWeightSpace R.lie d c wt ↔
        e x ∈ harrisCompactHighestWeightSpace D C P S hL c wt := by
    rw [mem_harrisMatrixCompactHighestWeightSpace_iff]
    change ((∀ X : 𝔲, X ∈ harrisUnitaryCompactLie n I d →
      (∀ i p q, c i p ≤ c i q → X.matrices i p q = 0) → R.lie X x = 0) ∧
      ∀ X : 𝔲, (∀ i p q, p ≠ q → X.matrices i p q = 0) →
        R.lie X x = (∑ i, ∑ p, wt i p * X.matrices i p p) • x) ↔ _
    change _ ↔ ((∀ X : 𝔲, X ∈ harrisUnitaryCompactLie n I d →
      (∀ i p q, c i p ≤ c i q → X.matrices i p q = 0) → π X (e x) = 0) ∧
      ∀ X : 𝔲, (∀ i p q, p ≠ q → X.matrices i p q = 0) →
        π X (e x) = (∑ i, ∑ p, wt i p * X.matrices i p p) • e x)
    simp only [← he, ← e.map_zero, ← e.map_smul, e.injective.eq_iff]
  refine ⟨c, hc, fun v ν hv => ?_⟩
  obtain ⟨hline, hweights⟩ := hlow v ν hv
  let lowestWeight : I → Fin n → ℂ := fun i p => ν i p + harrisPositiveNoncompactRootSum d c i p
  have hmap : (harrisMatrixCompactHighestWeightSpace R.lie d c lowestWeight).map e.toLinearMap =
      harrisCompactHighestWeightSpace D C P S hL c lowestWeight := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hmem lowestWeight y).mp hy
    · intro hx
      exact ⟨e.symm x, (hmem lowestWeight _).mpr (by simpa only [e.apply_symm_apply] using hx),
        e.apply_symm_apply x⟩
  refine ⟨(e.ofSubmodules _ _ hmap).finrank_eq.symm.trans hline, fun wt x hx hwt => ?_⟩
  apply hweights wt (e.symm x)
  · exact fun hz => hx (e.symm.injective (hz.trans e.symm.map_zero.symm))
  · exact (hmem wt _).mpr (by simpa only [e.apply_symm_apply] using hwt)

end Langlands.RealReductive.Bridge
