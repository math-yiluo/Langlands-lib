import Langlands.Representation.RealReductive.GlobalizationUniqueness
import Langlands.Representation.RealReductive.SmoothVectorsLie
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The topology of smooth vectors of a real reductive Hilbert representation -/

set_option autoImplicit false
noncomputable section
open Filter Function MeasureTheory _root_.Topology
open scoped _root_.Topology

namespace Langlands.RealReductive

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,b} G)

local notation "𝔤" => R.lieAlgebra
local notation "S" => smoothVectorsFrechet R π.toFrechet

/-- All smooth vectors with the topology of the Hilbert norms of their word derivatives. -/
def HilbertSmooth := ↥S

namespace HilbertSmooth

local notation "V" => HilbertSmooth R π

instance : AddCommGroup V := inferInstanceAs (AddCommGroup ↥S)
instance : Module ℂ V := inferInstanceAs (Module ℂ ↥S)
instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
instance : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

/-- The underlying smooth vector. -/
def toSmooth : V ≃ₗ[ℂ] S := LinearEquiv.refl ℂ S

/-- The infinitesimal action on smooth vectors. -/
def operator (X : 𝔤) : V →ₗ[ℂ] V where
  toFun x := (toSmooth R π).symm ⟨_, lieDerivativeFrechet_mem (toSmooth R π x).2 X⟩
  map_add' x y := (toSmooth R π).injective (Subtype.ext
    (lieDerivativeFrechet_add (toSmooth R π x).2 (toSmooth R π y).2 X))
  map_smul' c x := (toSmooth R π).injective (Subtype.ext
    (lieDerivativeFrechet_smul (toSmooth R π x).2 c X))

/-- Iterating in the same order as `iteratedLieDerivativeFrechet`. -/
def word : List 𝔤 → V →ₗ[ℂ] V
  | [] => LinearMap.id
  | X :: w => (operator R π X).comp (word w)

theorem word_val (w : List 𝔤) (x : V) : (toSmooth R π (word R π w x)).val =
    iteratedLieDerivativeFrechet R π.toFrechet w (toSmooth R π x).val := by
  induction w with
  | nil => rfl
  | cons X w ih => exact congrArg (lieDerivativeFrechet R π.toFrechet X) ih

/-- Simultaneous Hilbert coordinates, including the empty word. -/
def coordinates : V →ₗ[ℂ] (List 𝔤 → π.Space) :=
  LinearMap.pi fun w => (S).subtype.comp ((toSmooth R π).toLinearMap.comp (word R π w))

theorem coordinates_apply (x : V) (w : List 𝔤) : coordinates R π x w =
    iteratedLieDerivativeFrechet R π.toFrechet w (toSmooth R π x).val := word_val R π w x

theorem coordinates_injective : Injective (coordinates R π) := fun _ _ h =>
  (toSmooth R π).injective (Subtype.ext (congrFun h []))

instance : TopologicalSpace V := TopologicalSpace.induced (coordinates R π) inferInstance

theorem isEmbedding_coordinates : IsEmbedding (coordinates R π) :=
  (coordinates_injective R π).isEmbedding_induced

instance : IsTopologicalAddGroup V :=
  (isEmbedding_coordinates R π).isInducing.isTopologicalAddGroup (coordinates R π)
instance : ContinuousSMul ℂ V := continuousSMul_induced (coordinates R π)
instance : ContinuousSMul ℝ V := continuousSMul_induced ((coordinates R π).restrictScalars ℝ)
instance : T2Space V := (isEmbedding_coordinates R π).t2Space
instance : LocallyConvexSpace ℝ V :=
  LocallyConvexSpace.induced ((coordinates R π).restrictScalars ℝ)

/-- A single word derivative with values in the original Hilbert space. -/
def derivative (w : List 𝔤) : V →L[ℂ] π.Space :=
  ⟨(LinearMap.proj w).comp (coordinates R π),
    (continuous_apply w).comp (isEmbedding_coordinates R π).continuous⟩

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → V} :
    Continuous f ↔ ∀ w, Continuous fun z => derivative R π w (f z) :=
  (isEmbedding_coordinates R π).isInducing.continuous_iff.trans continuous_pi_iff

theorem derivative_operator (w : List 𝔤) (X : 𝔤) (x : V) :
    derivative R π w (operator R π X x) = derivative R π (w ++ [X]) x := by
  change coordinates R π _ w = coordinates R π _ _
  rw [coordinates_apply, coordinates_apply]
  exact iteratedLieDerivativeFrechet_lieDerivativeFrechet R π.toFrechet X w _

theorem continuous_operator (X : 𝔤) : Continuous (operator R π X) := by
  rw [continuous_iff]
  intro w
  simp only [derivative_operator]
  exact (derivative R π _).continuous

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem integral_iff (X : 𝔤) (x y : π.Space) :
    HasLieDerivativeFrechet R π.toFrechet X x y ↔
    ∀ t : ℝ, (∫ s in 0..t, π.action (R.exp (s • X)) y) = π.action (R.exp (t • X)) x - x := by
  have hc : Continuous (fun s : ℝ => π.action (R.exp (s • X)) y) :=
    π.continuous_action.comp ((R.continuous_exp.comp (continuous_id.smul continuous_const)).prodMk
      continuous_const)
  constructor
  · intro h t
    simpa only [zero_smul, R.exp_zero, map_one, one_apply_eq_self] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_action_exp_smul π h s)
        (hc.intervalIntegrable 0 t)
  · intro h
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hd' : HasDerivAt (fun s : ℝ => π.action (R.exp (s • X)) x) y 0 := by
      simpa only [h, sub_add_cancel, zero_smul, R.exp_zero, map_one,
        one_apply_eq_self] using hd.add_const x
    refine (hasDerivAt_iff_tendsto_slope.mp hd').congr' (Eventually.of_forall fun t => ?_)
    change slope (fun s : ℝ => π.action (R.exp (s • X)) x) 0 t = t⁻¹ • (π.action (R.exp (t • X)) x - x)
    rw [slope_def_module, sub_zero, zero_smul, R.exp_zero, map_one, one_apply_eq_self]

theorem mem_range_coordinates (f : List 𝔤 → π.Space) :
    f ∈ Set.range (coordinates R π) ↔ ∀ (w : List 𝔤) (X : 𝔤),
      HasLieDerivativeFrechet R π.toFrechet X (f w) (f (X :: w)) := by
  constructor
  · rintro ⟨x, rfl⟩ w X
    rw [coordinates_apply, coordinates_apply]
    exact ((mem_smoothVectorsFrechet_iff R π.toFrechet _).mp (toSmooth R π x).2 w).1 X
  · intro h
    have hw (w : List 𝔤) : iteratedLieDerivativeFrechet R π.toFrechet w (f []) = f w := by
      induction w with
      | nil => rfl
      | cons X w ih =>
        exact (congrArg (lieDerivativeFrechet R π.toFrechet X) ih).trans (h w X).lieDerivativeFrechet_eq
    have hs : f [] ∈ S := by
      refine (mem_smoothVectorsFrechet_iff _ _ _).mpr fun w => ⟨fun X => ?_, ?_⟩
      · rw [hw, hw]
        exact h w X
      · exact π.continuous_action.comp (continuous_id.prodMk continuous_const)
    refine ⟨(toSmooth R π).symm ⟨f [], hs⟩, funext fun w => ?_⟩
    rw [coordinates_apply]
    exact hw w

theorem isClosedEmbedding_coordinates : IsClosedEmbedding (coordinates R π) := by
  refine ⟨isEmbedding_coordinates R π, ?_⟩
  rw [show Set.range (coordinates R π) = {f | ∀ w X, HasLieDerivativeFrechet R π.toFrechet X (f w) (f (X :: w))} from Set.ext (mem_range_coordinates R π)]
  simp only [integral_iff, Set.ofPred_forall]
  refine isClosed_iInter fun w => isClosed_iInter fun X => isClosed_iInter fun t => isClosed_eq ?_ ?_
  · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact π.continuous_action.comp ((R.continuous_exp.comp (continuous_snd.smul continuous_const)).prodMk
      ((continuous_apply (X :: w) (A := fun _ => π.Space)).comp continuous_fst))
  · exact ((π.action (R.exp (t • X))).continuous.comp (continuous_apply w (A := fun _ => π.Space))).sub (continuous_apply w)

end HilbertSmooth
end Langlands.RealReductive
