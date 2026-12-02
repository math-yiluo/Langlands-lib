import Langlands.Shimura.Unitary.KottwitzGoodPrimesAdelic
import Langlands.Shimura.Unitary.KottwitzIntegralCharts

/-! # Almost every prime is a Kottwitz good prime for a compact open level -/

noncomputable section

open NumberField IsDedekindDomain Module Filter
open scoped NumberField TensorProduct

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {n : ℕ} (σ : CentralSimpleUnitaryData E K A n) [Module.Finite ℚ A]

/-- Every compact open level of the unitary similitude group has a finite set
of bad primes in Kottwitz's sense. -/
theorem kottwitzGoodPrimesCofinite : KottwitzGoodPrimesCofiniteStatement σ := by
  classical
  let : Algebra.IsCentral K A := σ.central
  let : IsSimpleRing A := σ.simple
  let : FiniteDimensional K A := σ.finite
  let b := Module.finBasis K A
  apply kottwitzGoodPrimesCofinite_of_integralCharts ((integralBasis K).smulTower b) σ
  have hsplit := eventually_all_placesAbove (eventually_integralSplitCharts b
    (by simpa only [pow_two] using σ.dimension))
  have htwo := eventually_all_placesAbove (eventually_integralCoefficients ((2 : K)⁻¹))
  have hb := eventually_all_placesAbove (eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_integralCoefficients (b.repr (σ.involution (b i)) j))
  filter_upwards [eventually_ramificationIdx_eq_one ℚ K, hsplit, htwo, hb] with p h₁ h₂ h₃ h₄
  have hunram : IsUnramifiedAt p K := fun q => h₁ q.1 q.2
  obtain ⟨c, hc⟩ := exists_integralUnramifiedChart σ.toSecondKindInvolution b
    (zero_lt_one.trans σ.rank_gt_one) hunram h₃ h₄ h₂
  refine ⟨hunram, c, fun x => ?_⟩
  change (∀ q : FinitePlacesAbove K p,
    c.charts q (PlaceTensor.placeTensorEquiv p A x q) ∈
      (q.1.adicCompletionIntegers K).toSubring.matrix) ↔ _
  rw [integralCoordinates_iff_places p b x]
  exact ⟨fun h q => (hc q _).mp (h q), fun h q => (hc q _).mpr (h q)⟩

end Langlands.Shimura.KottwitzUnramified
