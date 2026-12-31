import Langlands.Stabilization.Ordinary.Spectral.OuterDetection
import Langlands.Stabilization.Ordinary.Spectral.HeightCoordinates

/-! Ordinary density as an intrinsic tensor over the local height kernels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GroupScheme Langlands.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped Classical CategoryTheory.MonObj TensorProduct CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral

open KernelRank CentralDatum.Level LocalHeightProduct
attribute [local instance] Measures.haar secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G} {L : A.Level}
    {Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val)}

namespace ProductFibres

open private integrable_moment from Langlands.Stabilization.Ordinary.Spectral.ProductDensity

/-- The continuous coefficients need no support restriction. The middle kernel supplies it. -/
def momentForm {X : Type*} (C : ProductFibres L X) (k : Factors.Index Q) (x : X) (v : L.V) :
    C(C.H v, ℂ) →ₗ[ℂ] ℂ where
  toFun := C.moment k x v
  map_add' a b := by
    simp only [moment, ContinuousMap.add_apply, mul_add]
    exact integral_add (integrable_moment C k x v a) (integrable_moment C k x v b)
  map_smul' z a := by
    simp only [moment, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm _ z, integral_const_mul]

end ProductFibres

namespace LocalHeightProduct

abbrev Coefficients (L : A.Level) := ⨂[ℂ] v : L.V, C(localKernel L v, ℂ)

def asFunction (L : A.Level) : Coefficients L →ₗ[ℂ] ((∀ v, localKernel L v) → ℂ) :=
  functionTensorEvaluation (fun _ => ContinuousMap.coeFnLinearMap ℂ)

omit [LocallyOfFiniteType G.X.hom] in
theorem asFunction_injective (L : A.Level) : Function.Injective (asFunction L) :=
  functionTensorEvaluation_injective _ fun _ _ _ h => ContinuousMap.ext (congrFun h)

omit [LocallyOfFiniteType G.X.hom] in
theorem asFunction_sum {n : ℕ} (w : Fin n → ℂ) (c : Fin n → ∀ v : L.V, C(localKernel L v, ℂ))
    (y : ∀ v, localKernel L v) :
    asFunction L (∑ t, w t • PiTensorProduct.tprod ℂ (c t)) y = ∑ t, w t * ∏ v, c t v (y v) := by
  simp only [asFunction, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    functionTensorEvaluation_tprod]
  rfl

omit [LocallyOfFiniteType G.X.hom] in
theorem evaluate_sum {n : ℕ} (w : Fin n → ℂ) (c : Fin n → ∀ v : L.V, C(localKernel L v, ℂ))
    (a : ∀ v : L.V, C(localKernel L v, ℂ) →ₗ[ℂ] ℂ) :
    evaluate a (∑ t, w t • PiTensorProduct.tprod ℂ (c t)) = ∑ t, w t * ∏ v, a v (c t v) := by
  simp only [map_sum, map_smul, smul_eq_mul, evaluate_pure]

end LocalHeightProduct

namespace KernelRank.Factors.Realization

variable {m : L.Measures} (R : Realization m Q) (π : L.Unitary.{0}) (i : OuterIndex Q)
    (hG : IsConnectedReductive G) (hV : ∀ v, Sum.inl v ∈ L.V)

include hG hV in
theorem exists_densityTensor (g : L.Domain) :
    ∃ u : Coefficients L, ∀ y, asFunction L u y =
      (R.level (forget i)).density π (g * (coordinates L y).val) := by
  obtain ⟨n,w,c,he⟩ := R.density_expansion π (forget i) (fun v => (i v).property) hG hV id
  exact ⟨∑ t, w g t • PiTensorProduct.tprod ℂ (c g t),fun y =>
    (asFunction_sum (w g) (c g) y).trans (he g y).symm⟩

/-- The unique tensor representing the translated density on the product kernel. -/
def densityTensor (g : L.Domain) : Coefficients L :=
  (R.exists_densityTensor π i hG hV g).choose

theorem densityTensor_eq (g : L.Domain) (u : Coefficients L) :
    R.densityTensor π i hG hV g = u ↔ ∀ y, asFunction L u y =
      (R.level (forget i)).density π (g * (coordinates L y).val) := by
  have he := (R.exists_densityTensor π i hG hV g).choose_spec
  exact ⟨fun h => h ▸ he,fun h => asFunction_injective L (funext fun y => (he y).trans (h y).symm)⟩

variable [MeasurableSpace (Base L)] (dy : ∀ v, Measure (localKernel L v))
    [∀ v, (dy v).IsHaarMeasure] (s : Base L → L.Domain)

theorem trace_tensor {ν : Measure (Base L)} [SFinite ν]
    (hp : MeasurePreserving (fibres L dy s).point (ν.prod (Measure.pi dy)) m.dg)
    (ht : Traceable m π) (k : Index Q) :
    ordinaryTrace m π ht ((R.level (forget i)).test (LevelKernel.middle R.level k)) =
      ∫ x, evaluate ((fibres L dy s).momentForm k x) (R.densityTensor π i hG hV (s x)) ∂ν := by
  obtain ⟨n,w,c,he⟩ := R.density_expansion π (forget i) (fun v => (i v).property) hG hV s
  refine ((fibres L dy s).trace_product R π (forget i) k hp ht w c
    (ae_of_all _ fun x => ae_of_all _ (he x))).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hx : R.densityTensor π i hG hV (s x) = ∑ t, w x t • PiTensorProduct.tprod ℂ (c x t) :=
    (R.densityTensor_eq π i hG hV (s x) _).mpr fun y =>
      (asFunction_sum (w x) (c x) y).trans (he x y).symm
  let a : ∀ v : L.V, C(localKernel L v, ℂ) →ₗ[ℂ] ℂ := (fibres L dy s).momentForm k x
  exact ((congrArg (evaluate a) hx).trans (evaluate_sum (w x) (c x) a)).symm

end KernelRank.Factors.Realization
end Langlands.Stabilization.Ordinary.Spectral
