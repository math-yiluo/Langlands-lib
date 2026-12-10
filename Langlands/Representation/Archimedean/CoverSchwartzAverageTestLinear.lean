import Langlands.Representation.Archimedean.CoverSchwartzLeftAverage

/-! # Linearity of a compact translate average in its Schwartz test -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Langlands.RealReductive MeasureTheory

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] (p : E →* G) (hp : IsFiniteCentralCover p)
  [MeasurableSpace E] (μ : Measure E)

local notation "S" => CoverSchwartzSpace R p μ

private theorem continuous_coverSchwartzVal (f : S) : Continuous f.val := by
  obtain ⟨D, hD, hc, _, _⟩ := f.property
  simpa only [hD, coverLeftRightOrbit, inv_one, one_mul, Function.comp_def] using
    (hc []).comp (continuous_const.prodMk continuous_id : Continuous fun g : E => ((1 : E), g))

variable [IsTopologicalGroup E] [BorelSpace E] [MeasurableMul E] [μ.IsMulLeftInvariant]
  [SFinite μ] [SecondCountableTopology E]
  {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (κ : Measure X) [IsFiniteMeasure κ] (j : C(X, E))

/-- Compact weighted averaging at fixed weight is linear in the Schwartz test. -/
def coverSchwartzLeftAverageLinear (weight : C(X, ℂ)) : S →ₗ[ℂ] S where
  toFun := coverSchwartzLeftAverage R p hp μ κ j weight
  map_add' f g := by
    apply Subtype.ext
    funext x
    have hint (v : S) :
        Integrable (fun k : X => weight k * v.val ((j k)⁻¹ * x)) κ :=
      (weight.continuous.mul ((continuous_coverSchwartzVal R p μ v).comp
        (j.continuous.inv.mul continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp only [coverSchwartzLeftAverage_apply, Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (hint f) (hint g)
  map_smul' c f := by
    apply Subtype.ext
    funext x
    simp only [coverSchwartzLeftAverage_apply, Submodule.coe_smul, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    funext k
    ring

@[simp] theorem coverSchwartzLeftAverageLinear_apply (weight : C(X, ℂ)) (f : S) :
    coverSchwartzLeftAverageLinear R p hp μ κ j weight f =
      coverSchwartzLeftAverage R p hp μ κ j weight f := rfl

end Langlands.Archimedean
