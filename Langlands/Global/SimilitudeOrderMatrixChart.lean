import Langlands.Global.SimilitudeOrderCompletion
import Langlands.Shimura.Unitary.KottwitzChart
import Langlands.Shimura.Unitary.KottwitzCompletedLattices

/-! # Matrix charts of completed orders -/

noncomputable section

open Filter Module NumberField IsDedekindDomain
open scoped NumberField TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global

variable {B : Type} [Ring B] [Algebra ℚ B]

private theorem eventually_integral_coordinates_imp
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : Basis ι ℚ B) (b : Basis κ ℚ B) :
    ∀ᶠ v : Global.FinitePlace ℚ in cofinite, ∀ x : FiniteCompletion ℚ v ⊗[ℚ] B,
      (∀ i, (a.baseChange (FiniteCompletion ℚ v)).repr x i ∈ v.adicCompletionIntegers ℚ) →
      ∀ j, (b.baseChange (FiniteCompletion ℚ v)).repr x j ∈ v.adicCompletionIntegers ℚ := by
  have h := eventually_all.mpr fun i : ι => eventually_all.mpr fun j : κ =>
    KottwitzUnramified.eventually_integralCoefficients (b.repr (a i) j)
  filter_upwards [h] with v hv x hx j
  let F := FiniteCompletion ℚ v
  rw [← (b.baseChange F).sum_repr_mul_repr (a.baseChange F) x j]
  refine (v.adicCompletionIntegers ℚ).sum_mem fun i _ => mul_mem ?_ (hx i)
  rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  exact hv i j

variable [Module.Finite ℚ B]

/-- In any rational basis, integral coordinates describe a completed full order
at all but finitely many places. -/
theorem eventually_mem_localCompletedOrder_iff_basis (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {ι : Type*} [Fintype ι] (b : Basis ι ℚ B) :
    ∀ᶠ v : Global.FinitePlace ℚ in cofinite, ∀ x : FiniteCompletion ℚ v ⊗[ℚ] B,
      x ∈ localCompletedOrder Λ v ↔
        ∀ i, (b.baseChange (FiniteCompletion ℚ v)).repr x i ∈ v.adicCompletionIntegers ℚ := by
  obtain ⟨a, ha⟩ := exists_order_basis_span Λ hfg hspan
  filter_upwards [eventually_integral_coordinates_imp a b,
    eventually_integral_coordinates_imp b a] with v hab hba x
  rw [mem_localCompletedOrder ha]
  exact ⟨hab x, hba x⟩

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global AlgebraInvolution

variable {E B : Type} [Field E] [NumberField E] [Ring B] [Algebra E B]
  [Algebra ℚ B] [IsScalarTower ℚ E B] {v : Global.FinitePlace ℚ} {n : ℕ}

/-- The pullback of the product of integral matrix rings to the completed
algebra. -/
def completedMatrixOrder (φ : PlaceCharts E B v n) :
    Subring (FiniteCompletion ℚ v ⊗[ℚ] B) :=
  (integralMatrices E v n).comap (chartEquiv φ).toRingHom

variable [Module.Finite ℚ B] [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]

/-- At almost all rational places, the completed full order becomes the product
of the full integral matrix rings at the places of the center above it. -/
theorem eventually_completedMatrixOrder_eq (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (hn : finrank E B = n * n) :
    ∀ᶠ v : Global.FinitePlace ℚ in cofinite, ∃ φ : PlaceCharts E B v n,
      completedMatrixOrder φ = localCompletedOrder Λ v := by
  classical
  let b := Module.finBasis E B
  filter_upwards [eventually_all_placesAbove (eventually_integralSplitCharts b hn),
    eventually_mem_localCompletedOrder_iff_basis Λ hfg hspan ((integralBasis E).smulTower b)]
    with v hcharts hcoords
  let φ : PlaceCharts E B v n := fun w => (hcharts w).choose
  refine ⟨φ, SetLike.ext fun x => ?_⟩
  rw [hcoords, integralCoordinates_iff_places v b x]
  change (∀ w, φ w (PlaceTensor.placeTensorEquiv v B x w) ∈
    (w.1.adicCompletionIntegers E).toSubring.matrix) ↔ _
  exact forall_congr' fun w => (hcharts w).choose_spec _

end Langlands.Shimura.KottwitzUnramified
