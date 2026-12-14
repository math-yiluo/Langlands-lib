import Langlands.Shimura.Unitary.KottwitzExtensionLevel
import Langlands.Shimura.Unitary.KottwitzProductFibres
import Langlands.Shimura.Unitary.KottwitzGeometricRegularityComparisonProof

/-! # The common multiplier comparison in Kottwitz coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6000
universe u v w uU
open NumberField
open Langlands.BaseChange.Unitary Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.KottwitzLocal

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {n p l : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

open RelativeCM

/-- The extension and base points form the common multiplier chart, with the original
CM labels and all level, Frobenius, regularity and stable fibre comparisons. -/
theorem kottwitzCommonMultiplierChartComparison [NeZero n]
    (X : UnramifiedExtensionDatum.{u,v,w,uU} c θ l) :
    KottwitzCommonMultiplierChartComparison X := by
  have : Module.Finite ℚ A := by
    let : Fintype (K →+* ℂ) := Fintype.ofFinite _
    have : Module.Finite (PadicAlgCl p) (PadicAlgCl p ⊗[ℚ] A) :=
      Module.Finite.of_surjective X.geometric.coordinates.symm.toLinearEquiv.toLinearMap
        X.geometric.coordinates.symm.surjective
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (PadicAlgCl p)
  let hp := X.cmUnramified
  let D := X.extension
  refine ⟨chart E n hp D, D.scalarEquiv, baseEquivalence c hp D, upperEquivalence c hp D,
    cmLabel (E := E) (K := K) (p := p), fun i w => RingEquiv.refl _,
    fun i => upperCoefficients i n hp D, rfl, D.scalarEquiv_generator,
    fun i w => ⟨cmLabel_below i w, rfl⟩, ?_, ?_, baseEquivalence_multiplier c hp D,
    upperEquivalence_multiplier c hp D, baseEquivalence_level c hp D,
    upperEquivalence_level hp D X.geometric, upperEquivalence_twist c hp D, ?_, ?_⟩
  · intro x i w
    rfl
  · intro δ i w
    exact (evaluate_upperMatrix c hp D δ.val.1.val i w).symm
  · intro γ
    exact (kottwitzGeometricRegularityComparison X γ).trans (baseEquivalence_regular c hp D γ)
  · intro γ hγ
    exact ⟨ordinary_fibre c hp X γ hγ, norm_fibre c hp X γ hγ⟩

end Langlands.Shimura.KottwitzLocal
