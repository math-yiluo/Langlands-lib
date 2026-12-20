import Langlands.Analysis.CompactFibreIntegral
import Langlands.Analysis.CompactInductionRows
import Langlands.Analysis.FourierModelKernel

/-! # Fourier kernels of twisted compact picture orbits -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff FourierTransform

namespace Langlands.Analysis
open OperatorIdeals

variable {G X Y V U E F : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace X]
  [CompactSpace X] [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {μ : Measure G} {ν : Measure X} {η : Measure Y}
  {C : CompactInductionCoordinates μ ν (η.prod (volume : Measure E))}
  {i : Y → V} {δ : Y × E → ℂ} {f : G → ℂ}

/-- The normalized inducing action with an imaginary parameter in the
Fourier convention. The weight can include the square root of a modulus. -/
def fourierInducingAction (δ : Y × E → ℂ) (σ : Y → F →L[ℂ] F) (ξ : E) (p : Y × E) : F →L[ℂ] F :=
  (Complex.exp ((↑(-2 * Real.pi * ⟪p.2, ξ⟫) * Complex.I)) * δ p) • σ p.1

/-- A smooth extension of the translated, weighted test to affine slices.
The last coordinate is the variable dual to the induction parameter. -/
structure SmoothInductionSlice (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (C : CompactInductionCoordinates μ ν (η.prod (volume : Measure E))) (i : Y → V)
    (δ : Y × E → ℂ) (f : G → ℂ) where
  A : C(X × X, V →L[ℝ] U)
  b : C(X × X,U)
  g : U × E → ℂ
  compact : HasCompactSupport g
  smooth : ContDiff ℝ ∞ g
  L : Set V
  compactL : CompactSpace L
  finite : η (i ⁻¹' L) ≠ ⊤
  support : ∀ a v, v ∉ L → ∀ t, g (A a v + b a,t) = 0
  eq : ∀ x y z t, g (A (x,y) (i z) + b (x,y), t) =
    f ((C.k x)⁻¹ * C.j (y,z,t)) * δ (z,t)

namespace SmoothInductionSlice

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] in
/-- An affine family admitting continuous left inverses has a common compact
support. A coordinate measure finite on inverse images of compact sets
therefore supplies the required finite mass. -/
theorem nonempty_of_extension (A : C(X × X,V →L[ℝ] U)) (b : C(X × X,U))
    (R : C(X × X,U →L[ℝ] V)) (hR : ∀ a v, R a (A a v) = v)
    (g : U × E → ℂ) (hgc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x y z t, g (A (x,y) (i z) + b (x,y),t) = f ((C.k x)⁻¹ * C.j (y,z,t)) * δ (z,t))
    (hfin : ∀ L : Set V, IsCompact L → η (i ⁻¹' L) ≠ ⊤) : Nonempty (SmoothInductionSlice U C i δ f) := by
  obtain ⟨L,hL,hs⟩ := SchwartzModelKernel.exists_slice_support A b g hgc R hR
  exact ⟨⟨A,b,g,hgc,hg,L,isCompact_iff_compactSpace.mp hL,hfin L hL,hs,he⟩⟩

variable (D : SmoothInductionSlice U C i δ f)

instance compactSpaceL : CompactSpace D.L := D.compactL

/-- The kernel before applying the inducing representation. -/
def model : SchwartzModelKernel X E D.L :=
  SchwartzModelKernel.ofFourier D.A D.b D.g D.compact D.smooth D.support

variable (hi : Measurable i) (σ : Y → F →L[ℂ] F) (hn : ∀ z w, ‖σ z w‖ = ‖w‖)
  (hm : ∀ w, AEStronglyMeasurable (fun z => σ z w) η)

/-- The representation on the fibre, integrated in the remaining variables. -/
def fibre : C(D.L,ℂ) →L[ℂ] F →L[ℂ] F := compactFibreIntegral η i hi D.finite σ hn hm

/-- Fubini in the split variable gives precisely the Fourier transform of
the extended test, followed by the fibre action. -/
theorem row_eq [SFinite η] (ξ : E) (x y : X) (w : F)
    (h : Integrable (fun p => f ((C.k x)⁻¹ * C.j (y,p)) • fourierInducingAction δ σ ξ p w)
      (η.prod volume)) :
    C.row (fourierInducingAction δ σ ξ) f x y w = D.model.kernel (D.fibre hi σ hn hm) ξ (x,y) w := by
  have he : D.model.kernel (D.fibre hi σ hn hm) ξ (x,y) w =
      ∫ z, D.model.f ξ (x,y) (i z) • σ z w ∂η :=
    compactFibreIntegral_apply η i hi D.finite σ hn hm _ (D.model.smooth ξ (x,y)).continuous
      (D.model.support ξ (x,y)) w
  rw [he,CompactInductionCoordinates.row,integral_prod _ h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [model]
  rw [SchwartzModelKernel.ofFourier_apply,Real.fourier_eq',← integral_smul_const]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [fourierInducingAction,smul_apply,D.eq,smul_eq_mul,smul_smul]
  congr 1
  ring

variable [SFinite η] [SFinite ν] [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- The row integrability required by Fubini follows almost everywhere
from integrability of the weighted orbit in the uniform norm. -/
theorem integral_eq (ξ : E) (v : X → F) (φ : G → C(X,F))
    (hc : C.Covariant (fourierInducingAction δ σ ξ) φ v)
    (hf : Integrable (fun g => f g • φ g) μ) (x : X) :
    (∫ y, C.row (fourierInducingAction δ σ ξ) f x y (v y) ∂ν) =
      ∫ y, D.model.kernel (D.fibre hi σ hn hm) ξ (x,y) (v y) ∂ν := by
  have ha : Integrable (fun g => f g • φ g x) μ := (ContinuousMap.evalCLM ℂ x).integrable_comp hf
  have hu := C.haar.mul_left μ ((C.k x)⁻¹)
  refine integral_congr_ae ?_
  filter_upwards [(hu.integrable_comp_of_integrable ha).prod_right_ae,hc x] with y hy he
  refine D.row_eq hi σ hn hm ξ x y (v y) (hy.congr ?_)
  filter_upwards [he] with p hp
  exact congrArg (fun u => f ((C.k x)⁻¹ * C.j (y,p)) • u) hp

/-- For each continuous covariant orbit the integrated group action has
the same rows as the Fourier model. -/
theorem integrated_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [BorelSpace X] [SecondCountableTopologyEither X F] [IsFiniteMeasure ν]
    [TopologicalSpace G] [BorelSpace G] [IsFiniteMeasureOnCompacts μ]
    (π : G →* (H →L[ℂ] H)) (hnπ : ∀ g z, ‖π g z‖ = ‖z‖)
    (hmπ : ∀ z, AEStronglyMeasurable (fun g => π g z) μ) (J : H →L[ℂ] Lp F 2 ν)
    (ξ : E) (z : H) (v : X → F) (φ : G → C(X,F)) (hc : Continuous φ)
    (hj : ∀ g, J (π g z) = ContinuousMap.toLp 2 ν ℂ (φ g))
    (hφ : C.Covariant (fourierInducingAction δ σ ξ) φ v)
    (hf : Continuous f) (hs : HasCompactSupport f) :
    ∀ᵐ x ∂ν, J (integratedIsometricAction μ π hnπ hmπ f (hf.integrable_of_hasCompactSupport hs) z) x =
      ∫ y, D.model.kernel (D.fibre hi σ hn hm) ξ (x,y) (v y) ∂ν := by
  filter_upwards [C.integrated_row_of_continuous _ π hnπ hmπ J z v φ hc hj hφ f hf hs] with x hx
  exact hx.trans (D.integral_eq hi σ hn hm ξ v φ hφ
    ((hf.smul hc).integrable_of_hasCompactSupport hs.smul_right) x)

end SmoothInductionSlice
end Langlands.Analysis
