import Langlands.Global.GeneralLinearResidualBlockSwapAveragedKernel
import Langlands.Global.AdelicCoordinateInclusions
import Langlands.Global.Factors.CuspidalPairEisensteinOpenCellContinuity

/-! # The finite-place integral of the ordinary block-swap section fiber -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory NumberField

namespace Langlands.Global.GeneralLinearResidual

open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairEisenstein CuspidalPairEisenstein.Oneplace CuspidalPairEisenstein.OpenCellExhaustion
open CuspidalPairEisenstein.OpenCellContinuity (continuous_openCellUnipotent)
open HeckeFunctionalEquation (continuous_finiteAdditiveInclusion)
open FiniteAdelicGL (localIntegral)
open CuspidalPairBoundaryNonvanishing (partialEulerFactor)

universe u uQ

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ} (v : FinitePlace F)

local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "Rect" => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "μ" => localBlockSwapMeasure r t v

private local instance : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩

private theorem continuous_localMatrix : Continuous (localMatrix (a := t + 1) (b := r + 1) v) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_finiteAdditiveInclusion F v).comp ((continuous_apply j).comp (continuous_apply i))

variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {φ : AdelicGL F (r + t + 2) → ℂ}

/-- The ordinary twisted kernel is continuous on the adelic matrix domain. -/
theorem continuous_blockSwapTwistedKernel (hφ : IsSection T T' φ) (s : ℂ) (g : AdelicGL F (r + t + 2)) :
    Continuous (blockSwapTwistedKernel φ s g) :=
  (OpenCellContinuity.continuous_twisted hφ s).comp ((continuous_const.mul continuous_openCellUnipotent).mul continuous_const)

/-- The ordinary section fiber is continuous in the rectangular local coordinate. -/
theorem continuous_blockSwapSectionFiber (hφ : IsSection T T' φ) (s : ℂ) (g : AdelicGL F (r + t + 2)) (Z : Mat) :
    Continuous (blockSwapLocalFiber v (blockSwapTwistedKernel φ s g) Z) :=
  (continuous_blockSwapTwistedKernel hφ s g).comp ((continuous_localMatrix v).add continuous_const)

/-- Integrate the ordinary section on the matrix fiber of a base point at the specified
finite place, with mass one on the integral matrices. -/
def blockSwapSectionFiberIntegral (φ : AdelicGL F (r + t + 2) → ℂ) (s : ℂ)
    (g : AdelicGL F (r + t + 2)) (Z : Mat) : ℂ :=
  ∫ X, blockSwapLocalFiber v (blockSwapTwistedKernel φ s g) Z X ∂μ

variable {D : CuspidalSpectralPresentation.{u, uQ} T} {D' : CuspidalSpectralPresentation.{u, uQ} T'}
  {hvD : v ∉ D.exceptional} {hvD' : v ∉ D'.exceptional}

/-- The spherical kernel is constant on the open cosets of the integral matrices. -/
theorem continuous_blockSwapSphericalKernel (d : BlockSwapSphericalParameters D D' v hvD hvD')
    (s : ℂ) : Continuous (d.kernel s) := by
  rw [continuous_iff_continuousAt]
  intro X
  let H := Shahidi.integralMatrices (CompletionPadic.padicField v) (t + 1) (r + 1)
  let U := (fun Y : Rect => Y - X) ⁻¹' (H : Set Rect)
  have ho : IsOpen U := (isOpen_integralMatrices r t v).preimage (continuous_id.sub continuous_const)
  have hX : X ∈ U := by change X - X ∈ H; rw [sub_self]; exact H.zero_mem
  refine ContinuousAt.congr (f := fun _ => d.kernel s X) continuousAt_const ?_
  filter_upwards [ho.mem_nhds hX] with Y hY
  have hy : ∀ i j, (Y - X) i j ∈ v.adicCompletionIntegers F :=
    (mem_integralMatrices_iff r t v (Y - X)).1 hY
  have he : X + (Y - X) = Y := by abel
  simpa only [he] using (d.kernel_add_integral s X (Y - X) hy).symm

set_option maxHeartbeats 800000 in
/-- At an integral base point, the ordinary local section fiber has the same integral
as the spherical Borel kernel times the value at the base point, assuming both
local integrals are absolutely convergent. -/
theorem blockSwapSectionFiberIntegral_eq_mul
    {S : Finset (FinitePlace F)} (hφ : IsSection T T' φ)
    (hsph : IsSphericalSectionOutside T T' S φ) (hv : v ∉ S)
    (Dd : CuspidalSpectralPresentation.{u, uQ} (dualRealization T')) (hvDd : v ∉ Dd.exceptional)
    (d : BlockSwapSphericalParameters D D' v hvD hvD') (s : ℂ)
    (Z : Mat) (hZ : ∀ i j, matrixComponent v Z i j ∈ v.adicCompletionIntegers F)
    (g : AdelicGL F (r + t + 2)) (hg : comp F (r + t + 2) v g ∈ localIntegral F (r + t + 2) v)
    (hI : Integrable (blockSwapLocalFiber v (blockSwapTwistedKernel φ s g) Z) μ)
    (hJ : Integrable (d.kernel s) μ) :
    blockSwapSectionFiberIntegral v φ s g Z = (∫ X, d.kernel s X ∂μ) * blockSwapTwistedKernel φ s g Z := by
  have h₁ := (integral_localBlockSwapCompactAverage v (continuous_blockSwapSectionFiber v hφ s g Z) hI).2
  have h₂ := (integral_localBlockSwapCompactAverage v (continuous_blockSwapSphericalKernel v d s) hJ).2
  have hpt := localBlockSwapCompactAverage_fiber_eq v hφ hsph hv D D' Dd hvD hvD' hvDd d s Z hZ g hg
  calc
    _ = ∫ X, averagedBlockSwapSectionFiber v φ s g Z X ∂μ := h₁.symm
    _ = ∫ X, localBlockSwapCompactAverage v (d.kernel s) X * blockSwapTwistedKernel φ s g Z ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = _ := (integral_mul_const _ _).trans (congrArg (· * blockSwapTwistedKernel φ s g Z) h₂)

/-- The ordinary local integral has the Rankin–Selberg Euler-factor multiplier on one
common right half-plane at every spherical place, whenever the ordinary fiber is integrable. -/
theorem exists_blockSwapSectionFiberIntegral_eq_eulerFactor
    {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S)
    (Dd : CuspidalSpectralPresentation.{u, uQ} (dualRealization T')) (hDd : Dd.exceptional ⊆ S)
    (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ) :
    ∃ σ : ℝ, ∀ (s : ℂ), σ < s.re → ∀ w : {w : FinitePlace F // w ∉ S},
      ∀ (Z : Mat) (_hZ : ∀ i j, matrixComponent w.val Z i j ∈ w.val.adicCompletionIntegers F)
        (g : AdelicGL F (r + t + 2)) (_hg : comp F (r + t + 2) w.val g ∈ localIntegral F (r + t + 2) w.val),
        Integrable (blockSwapLocalFiber w.val (blockSwapTwistedKernel φ s g) Z)
          (localBlockSwapMeasure r t w.val) →
        blockSwapSectionFiberIntegral w.val φ s g Z =
          (partialEulerFactor D D' hD hD' w s / partialEulerFactor D D' hD hD' w (s + 1)) *
            blockSwapTwistedKernel φ s g Z := by
  obtain ⟨σ, hσ⟩ := exists_localBlockSwapSphericalFactors D D' hD hD'
  refine ⟨σ, ?_⟩
  intro s hs w Z hZ g hg hI
  obtain ⟨d⟩ := BlockSwapSphericalParameters.nonempty
    (D := D) (D' := D') (v := w.val)
    (hv := fun h => w.property (hD h)) (hv' := fun h => w.property (hD' h))
  obtain ⟨hJ, hvalue⟩ := hσ s hs w d
  exact (blockSwapSectionFiberIntegral_eq_mul w.val hφ hsph w.property Dd
    (fun h => w.property (hDd h)) d s Z hZ g hg hI hJ).trans
    (congrArg (· * blockSwapTwistedKernel φ s g Z) hvalue)

end Langlands.Global.GeneralLinearResidual
