import Langlands.Covering.CentralCoverAutomorphicForms

/-! # Locality of archimedean derivatives on finite central coverings

The action of the complex enveloping algebra of `G(F∞)` on plot-smooth functions is local:
the germ of `D f` at a point depends only on the germ of `f` there. Two archimedean slices of
one function on a covering `π : E → G(𝔸)` at one point agree near the identity of `G(F∞)`,
because a covering map is open. Hence every derivative of a function on the covering at a
point does not depend on the slice on which it is computed, and the weighted derivatives that
define the topology of `UniformGrowthFrechetSpace` are complex linear. -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry NumberField Filter Topology
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct ENNReal

set_option autoImplicit false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.Geometry.Manifold

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}

/-- The derivative of a plot-smooth function in a direction of the Lie algebra at a point
depends only on the germ of the function at that point. -/
theorem plotSmoothDifferential_apply_eq_of_eventuallyEq (X : smoothModel F d)
    {f f' : InfinitePlotSmoothFunctions F G} {g : InfiniteAdelicGroupPoints F G}
    (hff' : f.val =ᶠ[𝓝 g] f'.val) :
    (plotSmoothDifferential F G hsmooth X f).val g =
      (plotSmoothDifferential F G hsmooth X f').val g := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  have ht : Tendsto (fun h : InfiniteAdelicGroupPoints F G => g * h) (𝓝 1) (𝓝 g) := by
    exact (by fun_prop : Continuous fun h : InfiniteAdelicGroupPoints F G => g * h).tendsto' 1 g
      (mul_one g)
  have hL : (fun h => f.val (g * h)) =ᶠ[𝓝 1] (fun h => f'.val (g * h)) := ht.eventually hff'
  change mvfderiv 𝓘(ℝ, smoothModel F d) (fun h => f.val (g * h)) 1 X =
    mvfderiv 𝓘(ℝ, smoothModel F d) (fun h => f'.val (g * h)) 1 X
  simp only [mvfderiv, hL.mfderiv_eq]
  rfl

/-- Germ locality of the derivative in a direction of the Lie algebra. -/
theorem plotSmoothDifferential_eventuallyEq (X : smoothModel F d)
    {f f' : InfinitePlotSmoothFunctions F G} {g : InfiniteAdelicGroupPoints F G}
    (hff' : f.val =ᶠ[𝓝 g] f'.val) :
    (plotSmoothDifferential F G hsmooth X f).val =ᶠ[𝓝 g]
      (plotSmoothDifferential F G hsmooth X f').val :=
  hff'.eventuallyEq_nhds.mono fun _ hx => plotSmoothDifferential_apply_eq_of_eventuallyEq X hx

/-- **Germ locality of the enveloping action.** If two plot-smooth functions agree near a
point, so do their images under every element of the complex enveloping algebra. -/
theorem plotSmoothEnvelopingAction_eventuallyEq
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (D : AdelicEnvelopingAlgebra F G hsmooth)
    {f f' : InfinitePlotSmoothFunctions F G} {g : InfiniteAdelicGroupPoints F G}
    (hff' : f.val =ᶠ[𝓝 g] f'.val) :
    (plotSmoothEnvelopingAction F G hsmooth hcalc D f).val =ᶠ[𝓝 g]
      (plotSmoothEnvelopingAction F G hsmooth hcalc D f').val := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  revert f f' g
  obtain ⟨y, rfl⟩ := RingCon.mkₐ_surjective (α := ℂ)
    (UniversalEnvelopingAlgebra.ringCon ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G))) D
  change ∀ {f f' : InfinitePlotSmoothFunctions F G} {g : InfiniteAdelicGroupPoints F G},
    f.val =ᶠ[𝓝 g] f'.val →
    (plotSmoothEnvelopingAction F G hsmooth hcalc
        (UniversalEnvelopingAlgebra.mkAlgHom ℂ _ y) f).val =ᶠ[𝓝 g]
      (plotSmoothEnvelopingAction F G hsmooth hcalc
        (UniversalEnvelopingAlgebra.mkAlgHom ℂ _ y) f').val
  induction y using TensorAlgebra.induction with
  | algebraMap z =>
    intro f f' g hff'
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, Submodule.coe_smul]
    exact hff'.fun_comp (z • ·)
  | «ι» X =>
    intro f f' g hff'
    change (plotSmoothEnvelopingAction F G hsmooth hcalc (UniversalEnvelopingAlgebra.ι ℂ X)
        f).val =ᶠ[𝓝 g]
      (plotSmoothEnvelopingAction F G hsmooth hcalc (UniversalEnvelopingAlgebra.ι ℂ X) f').val
    simp only [plotSmoothEnvelopingAction_generator]
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      simp only [complexPlotSmoothLieAction_tmul, LinearMap.smul_apply, Submodule.coe_smul]
      exact (plotSmoothDifferential_eventuallyEq X hff').fun_comp (z • ·)
    | add X Y hX hY =>
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
      exact hX.add hY
  | mul y z hy hz =>
    intro f f' g hff'
    simp only [map_mul, Module.End.mul_apply]
    exact hy (hz hff')
  | add y z hy hz =>
    intro f f' g hff'
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
    exact (hy hff').add (hz hff')

end Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]

/-- Two archimedean slices of one function at one point of a covering agree near the
identity of `G(F∞)`: every point of `G(F∞)` near the identity is the image of a point of the
covering near the identity, because a covering map is open. -/
theorem IsArchimedeanSlice.eventuallyEq {π : E →* AdelicGroupPoints F G}
    (hπ : IsCoveringMap π) {φ : E → ℂ} {e : E} {h h' : InfiniteAdelicGroupPoints F G → ℂ}
    (hh : IsArchimedeanSlice π φ e h) (hh' : IsArchimedeanSlice π φ e h') :
    h =ᶠ[𝓝 1] h' := by
  have hV := hh.and hh'
  have himage := hπ.isOpenMap.image_mem_nhds hV
  rw [map_one] at himage
  have ht : Tendsto (AdelicGroupPoints.ofInfinite F G) (𝓝 1) (𝓝 1) := by
    exact (AdelicGroupPoints.ofInfinite F G).continuous.tendsto' 1 1
      (map_one (AdelicGroupPoints.ofInfinite F G) :)
  filter_upwards [ht himage] with x hx
  obtain ⟨y, ⟨hy, hy'⟩, hyx⟩ := hx
  rw [← hy x hyx, hy' x hyx]

variable {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- The derivative at the identity of a plot-smooth archimedean slice of a function on a
covering at a point does not depend on the slice. -/
theorem plotSmoothEnvelopingAction_slice_eq {π : E →* AdelicGroupPoints F G}
    (hπ : IsCoveringMap π) {φ : E → ℂ} {e : E} {h h' : InfinitePlotSmoothFunctions F G}
    (hh : IsArchimedeanSlice π φ e h.val) (hh' : IsArchimedeanSlice π φ e h'.val)
    (D : AdelicEnvelopingAlgebra F G hsmooth) :
    (plotSmoothEnvelopingAction F G hsmooth hcalc D h).val 1 =
      (plotSmoothEnvelopingAction F G hsmooth hcalc D h').val 1 :=
  (plotSmoothEnvelopingAction_eventuallyEq hcalc D (IsArchimedeanSlice.eventuallyEq hπ hh hh')).eq_of_nhds

end Langlands.Covering.CentralCover
