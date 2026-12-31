import Langlands.Stabilization.Ordinary.Spectral.TensorDensity
import Langlands.Stabilization.Ordinary.Spectral.SliceOperators

/-! The local densities compute traces on one-coordinate slices of the full convolution. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 250000

open AlgebraicGeometry CategoryTheory MeasureTheory Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Analysis.OperatorIdeals
open scoped CategoryTheory.MonObj Classical CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct

open KernelRank CentralDatum.Level LevelTensor
open private countable from Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct
attribute [local instance] countable Measures.haar secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} {L : A.Level}
    (g : L.Domain) (v : L.V) (y : ∀ w, localKernel L w)

/-- Local group argument on the height fibre. -/
def argument : C(localKernel L v, PlaceGroupPoints F G v.val) :=
  ⟨fun z => g.val v * z.val,continuous_const.mul continuous_subtype_val⟩

/-- The point of the level domain with all but one kernel coordinate held fixed. -/
def vary (z : localKernel L v) : L.Domain := translate L g (Function.update y v z)

theorem closed_vary : Topology.IsClosedEmbedding (vary g v y) :=
  (closed_translate L g).comp (isClosedEmbedding_update y v)

variable (Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val))

private def shift (d : (Q v).H) : localKernel L v :=
  ⟨(g.val v)⁻¹ * d.val * g.val v,by
    have hd : contribution L v d.val = 1 := compact_le L v (Q v).H (Q v).compact d.property
    change contribution L v _ = 1
    rw [map_mul, map_mul, map_inv, hd, mul_one, inv_mul_cancel]⟩

private theorem shift_argument (d : (Q v).H) (z : localKernel L v) :
    argument g v (shift g v Q d * z) = d.val * argument g v z := by
  change g.val v * ((g.val v)⁻¹ * d.val * g.val v * z.val) = d.val * (g.val v * z.val)
  simp only [mul_assoc, mul_inv_cancel_left]

private theorem shift_vary (d : (Q v).H) (z : localKernel L v) :
    vary g v y (shift g v Q d * z) = (Factors.includeCompact Q v d).val * vary g v y z := by
  apply Subtype.ext
  funext w
  change g.val w * (Function.update y v (shift g v Q d * z) w).val =
    (Pi.mulSingle v d.val : PlacesPoints F G L.V) w * (g.val w * (Function.update y v z w).val)
  by_cases hw : w = v
  · subst w
    rw [Function.update_self, Function.update_self, Pi.mulSingle_eq_same]
    exact shift_argument g v Q d z
  · simp [Function.update_of_ne hw,Pi.mulSingle_eq_of_ne hw]

variable [LocallyOfFiniteType G.X.hom] {m : L.Measures} {Q}
    (R : Factors.Realization m Q) (dy : ∀ v, Measure (localKernel L v)) [∀ v, (dy v).IsHaarMeasure]
    (τ : ∀ v : L.V, UnitaryClass.{0,0} (PlaceGroupPoints F G v.val))

/-- The operator integrates the local model with its own height measure. -/
def atPlace (a : C_c(L.Domain, ℂ)) : (τ v).model.P.space →L[ℂ] (τ v).model.P.space :=
  sliceOperator (τ v) (dy v) (argument g v) (restrictSlice (closed_vary g v y) a)

theorem atPlace_mem (i : Factors.Index Q) (b : C_c(L.Domain, ℂ)) (x : (τ v).model.P.space) :
    atPlace g v y dy τ (outerProduct m (R.level i).kernel b) x ∈
      image Q τ (R.level i).kernel v := by
  have := m.lc
  exact slice_image (τ v) (dy v) (argument g v) m.dg (Factors.includeCompact Q v) (Q v).H.subtype
    (closed_vary g v y) (R.level i).kernel b (UnitaryOrbit.involution (R.level i).kernel)
    (shift g v Q) (shift_vary g v y Q) (shift_argument g v Q) x

/-- For each fixing of the remaining coordinates, the same density used on the
joint fibre computes the local character of the restricted kernel. -/
theorem atPlace_trace (ha : Admissible Q τ) (i : Factors.Index Q) (b : C_c(L.Domain, ℂ)) :
    let a := outerProduct m (R.level i).kernel b
    IsTraceClass (atPlace g v y dy τ a) ∧ operatorTrace (atPlace g v y dy τ a) =
      ∫ z, a (vary g v y z) * factor τ R ha i v (argument g v z) ∂dy v := by
  let := finite_level τ R ha i
  exact slice_trace (τ v) (dy v) (argument g v) _ _ (atPlace_mem g v y R dy τ i b)

end Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct
