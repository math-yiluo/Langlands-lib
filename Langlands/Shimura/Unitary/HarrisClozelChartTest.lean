import Langlands.Shimura.Unitary.HarrisClozelFactoredTest
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Langlands.Automorphic.GroupSchemeManifoldSmooth
import Langlands.Global.InfiniteAdelicModularCharacter

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped Classical CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.LinearLieGroup
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Shimura.ClozelRealPlace

variable {H : Type} [Group H] [TopologicalSpace H] {f : H → ℂ}

/-- A continuous compactly supported test whose pullbacks by continuous
homomorphisms from archimedean reductive point groups are plot-smooth. -/
def IsRealChartTest (f : H → ℂ) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ ρ : InfiniteAdelicGroupPoints F G →* H, Continuous ρ →
      (fun x => f (ρ x)) ∈ InfinitePlotSmoothFunctions F G

/-- Smooth functions in finite-dimensional algebra coordinates satisfy the
pullback criterion whenever the test has compact support. -/
theorem isRealChartTest_of_unitHom {B : Type} [NormedRing B] [NormedAlgebra ℝ B]
    [FiniteDimensional ℝ B] [CompleteSpace B] (r : H →* Bˣ) (hr : Continuous r)
    (hc : HasCompactSupport f) (ψ : B → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (he : ∀ g, f g = ψ (r g : B)) : IsRealChartTest f := by
  refine ⟨?_, hc, ?_⟩
  · rw [funext he]
    exact hψ.continuous.comp (Units.continuous_val.comp hr)
  intro F _ _ G _ _ hG ρ hρ
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.reductiveChartedSpace F G hG
  let := InfiniteAdelicGroupPoints.reductiveLieGroup F G hG
  let M := InfiniteAdelicGroupPoints.smoothModel F hG.smoothDimension
  let : FiniteDimensional ℝ M := inferInstance
  let m : Measure (InfiniteAdelicGroupPoints F G) := Measure.haar
  have h := finiteDimensionalUnitHomSmooth M (InfiniteAdelicGroupPoints F G) B m
    (r.comp ρ) (hr.comp hρ)
  rw [funext he]
  refine (InfiniteAdelicGroupPoints.reductive_isPlotSmooth_iff_contMDiff F G hG
    (fun x => ψ (r (ρ x) : B))).mpr ?_
  exact hψ.contMDiff.comp (Units.contMDiff_val.comp h)

/-- The matrix-entry test condition of the real-place hypotheses implies
smoothness in any continuous complex matrix representation. -/
theorem isRealChartTest_of_matrix {n : ℕ} (r : H →* ComplexGroup n) (hr : Continuous r)
    (hf : IsTestFunction (fun g => (r g : MatrixAlgebra n)) f) : IsRealChartTest f := by
  obtain ⟨hc, ψ, hψ, he⟩ := hf
  let coord : MatrixAlgebra n →ₗ[ℝ] (Fin n → Fin n → ℂ) :=
    { toFun := fun x i j => x () i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact isRealChartTest_of_unitHom r hr hc (ψ ∘ coord)
    (hψ.comp coord.toContinuousLinearMap.contDiff) he

/-- The normalized trace of a continuous finite-dimensional representation
of a compact group is a real chart test. -/
theorem isRealChartTest_character [CompactSpace H] {W : Type} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (r : Representation ℂ H W)
    (hr : ∀ (v : W) (l : W →ₗ[ℂ] ℂ), Continuous fun g => l (r g v)) (c : ℂ) :
    IsRealChartTest (fun g => LinearMap.trace ℂ W (r g) / c) := by
  let b := Module.finBasis ℂ W
  let m := Module.finrank ℂ W
  let R : H →* (Matrix (Fin m) (Fin m) ℂ)ˣ :=
    (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp r.asGroupHom
  have hR : Continuous R := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    apply continuous_matrix
    intro i j
    change Continuous fun g => LinearMap.toMatrixAlgEquiv b (r g) i j
    simp only [LinearMap.toMatrixAlgEquiv_apply]
    exact hr (b j) (b.coord i)
  refine isRealChartTest_of_unitHom R hR (HasCompactSupport.of_compactSpace _)
    (fun x => Matrix.trace x / c) ?_ ?_
  · simp only [div_eq_mul_inv]
    exact (Matrix.traceLinearMap (Fin m) ℝ ℂ).toContinuousLinearMap.contDiff.mul contDiff_const
  · intro g
    exact congrArg (fun z : ℂ => z / c) (LinearMap.trace_eq_matrix_trace ℂ b (r g))

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {w : NumberField.InfinitePlace F}

theorem IsRealChartTest.of_chart (hf : IsRealChartTest f) (hG : IsConnectedReductive G)
    (e : PlaceGroupPoints F G (.inl w) ≃ₜ* H) :
    IsArchimedeanTestAt F G w (fun x => f (e x)) := by
  refine ⟨hf.1.comp e.continuous, hf.2.1.comp_homeomorph e.toHomeomorph, ?_⟩
  let p := InfiniteAdelicGroupPoints.atPlace F G w
  exact hf.2.2 F G hG (e.toMonoidHom.comp p.toMonoidHom) (e.continuous.comp p.continuous_toFun)

/-- Products of real tests in independent coordinates give regular archimedean factors. -/
theorem isArchimedeanTestAt_chartProduct (hG : IsConnectedReductive G)
    {I : Type} [Fintype I] {Y : I → Type} [∀ i, Group (Y i)] [∀ i, TopologicalSpace (Y i)]
    [∀ i, T2Space (Y i)] (e : PlaceGroupPoints F G (.inl w) ≃ₜ* ∀ i, Y i)
    (φ : ∀ i, Y i → ℂ) (hφ : ∀ i, IsRealChartTest (φ i)) :
    IsArchimedeanTestAt F G w (fun g => ∏ i, φ i (e g i)) := by
  refine ⟨continuous_finsetProd _ (fun i _ => (hφ i).1.comp ((continuous_apply i).comp e.continuous)),
    hasCompactSupport_chartProduct e φ (fun i => (hφ i).2.1), ?_⟩
  let p := InfiniteAdelicGroupPoints.atPlace F G w
  let R (i : I) : InfiniteAdelicGroupPoints F G →* Y i :=
    (Pi.evalMonoidHom Y i).comp (e.toMonoidHom.comp p.toMonoidHom)
  have hs (i : I) := (hφ i).2.2 F G hG (R i)
    ((continuous_apply i).comp (e.continuous.comp p.continuous_toFun))
  intro V _ _ M _ _ a ha
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff
  exact contMDiff_finsetProd fun i _ => hs i V M a ha

end Langlands.Shimura.HarrisClozel
