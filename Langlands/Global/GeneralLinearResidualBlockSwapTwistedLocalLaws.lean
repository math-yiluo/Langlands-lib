import Langlands.Global.GeneralLinearResidualBlockSwapOneplaceIntegral
import Langlands.Global.GeneralLinearResidualBlockSwapFiberIntegrability
import Langlands.Global.GeneralLinearResidualBlockSwapEulerProduct

/-! # Local integral laws of the ordinary block-swap section kernel -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory NumberField

namespace Langlands.Global.GeneralLinearResidual

open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairEisenstein CuspidalPairEisenstein.Oneplace CuspidalPairEisenstein.OpenCellExhaustion
open FiniteAdelicGL (localIntegral)
open CuspidalPairBoundaryNonvanishing (partialEulerFactor)

universe u uQ

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "LocalMat" v:max =>
  Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)

private local instance : MeasurableSpace Mat := borel Mat
private local instance : BorelSpace Mat := ⟨rfl⟩
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v

variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {φ : AdelicGL F (r + t + 2) → ℂ}
  {D : CuspidalSpectralPresentation.{u, uQ} T} {D' : CuspidalSpectralPresentation.{u, uQ} T'}

/-- The local integral law at a finite place `v` and an adelic base point `Z` with multiplier
`L`: the local fiber `X ↦ f (localMatrix v X + Z)` is integrable for the volume-one measure,
invariant under translation by integral matrices, and has integral `L * f Z`. -/
def HasBlockSwapLocalLaw (v : FinitePlace F) (f : Mat → ℂ) (L : ℂ) (Z : Mat) : Prop :=
  Integrable (blockSwapLocalFiber v f Z) (localBlockSwapMeasure r t v) ∧
  (∀ X Y : LocalMat v, (∀ i j, Y i j ∈ v.adicCompletionIntegers F) →
    blockSwapLocalFiber v f Z (X + Y) = blockSwapLocalFiber v f Z X) ∧
  (∫ X, blockSwapLocalFiber v f Z X ∂localBlockSwapMeasure r t v) = L * f Z

/-- For an integrable ordinary block-swap section kernel, almost every base point integral
outside `A` has, at each spherical place `w ∉ A`, an integrable local fiber, invariant under
integral translations, whose integral is the local Euler-factor quotient times the value at
the base point. -/
theorem exists_ae_blockSwapTwistedKernel_localLaws
    {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S)
    (Dd : CuspidalSpectralPresentation.{u, uQ} (dualRealization T')) (hDd : Dd.exceptional ⊆ S)
    (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g : AdelicGL F (r + t + 2),
      (∀ w ∉ S, comp F (r + t + 2) w g ∈ localIntegral F (r + t + 2) w) →
      ∀ (haar : Measure Mat) [haar.IsAddLeftInvariant],
      Integrable (blockSwapTwistedKernel φ s g) haar →
      ∀ (A : Finset (FinitePlace F)) (w : {w : FinitePlace F // w ∉ S}), w.1 ∉ A →
        ∀ᵐ Z ∂haar.restrict (integralOutside F r t A),
          HasBlockSwapLocalLaw w.1 (blockSwapTwistedKernel φ s g)
            (partialEulerFactor D D' hD hD' w s / partialEulerFactor D D' hD hD' w (s + 1)) Z := by
  obtain ⟨σ, hσ⟩ := exists_blockSwapSectionFiberIntegral_eq_eulerFactor hD hD' Dd hDd hφ hsph
  refine ⟨σ, fun s hs g hg haar _ hf A w hwA => ?_⟩
  have hZint : ∀ᵐ Z ∂haar.restrict (integralOutside F r t A),
      ∀ i j, matrixComponent w.1 Z i j ∈ w.1.adicCompletionIntegers F := by
    rw [ae_restrict_iff' (measurableSet_integralOutside A)]
    exact Filter.Eventually.of_forall fun Z hZ => hZ w.1 hwA
  have hinv : ∀ᵐ Z ∂haar.restrict (integralOutside F r t A),
      ∀ X Y : LocalMat w.1, (∀ i j, Y i j ∈ w.1.adicCompletionIntegers F) →
        blockSwapLocalFiber w.1 (blockSwapTwistedKernel φ s g) Z (X + Y) =
          blockSwapLocalFiber w.1 (blockSwapTwistedKernel φ s g) Z X := by
    filter_upwards [hZint] with Z hZ
    exact fun X Y hY => blockSwapLocalFiber_twistedKernel_add_integral hsph.1 s w.1 w.2 Z hZ g
      (hg w.1 w.2) X Y hY
  have hint := ae_integrable_blockSwapLocalFiber haar A w.1 hwA hf (by
    filter_upwards [hinv] with Z hZ
    exact ⟨(continuous_blockSwapSectionFiber w.1 hφ s g Z).aestronglyMeasurable, hZ⟩)
  filter_upwards [hZint, hinv, hint] with Z hZ hZinv hZi
  exact ⟨hZi, hZinv, hσ s hs w Z hZ g (hg w.1 w.2) hZi⟩

/-- On a right half-plane, the integral of an integrable ordinary block-swap section kernel
over the adelic matrices is the partial pair Euler-product quotient times its integral over
the matrices integral outside `S`. -/
theorem exists_integral_blockSwapTwistedKernel_eq_partialBlockSwapScalar_mul
    {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S)
    (Dd : CuspidalSpectralPresentation.{u, uQ} (dualRealization T')) (hDd : Dd.exceptional ⊆ S)
    (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g : AdelicGL F (r + t + 2),
      (∀ w ∉ S, comp F (r + t + 2) w g ∈ localIntegral F (r + t + 2) w) →
      ∀ (haar : Measure Mat) [haar.IsAddLeftInvariant],
      Integrable (blockSwapTwistedKernel φ s g) haar →
      ∫ Y, blockSwapTwistedKernel φ s g Y ∂haar =
        partialBlockSwapScalar D D' hD hD' s *
          ∫ Y in integralOutside F r t S, blockSwapTwistedKernel φ s g Y ∂haar := by
  obtain ⟨σ₁, hσ₁⟩ := hasProd_partialBlockSwapScalar D D' hD hD'
  obtain ⟨σ₂, hσ₂⟩ := exists_ae_blockSwapTwistedKernel_localLaws hD hD' Dd hDd hφ hsph
  refine ⟨max σ₁ σ₂, fun s hs g hg haar _ hf => ?_⟩
  refine integral_eq_hasProd_mul_setIntegral haar S hf
    (hσ₁ s (lt_of_le_of_lt (le_max_left _ _) hs)) fun A _ w hw => ?_
  exact setIntegral_integralOutside_cons_eq_mul_of_fiberIntegral haar A w.1 hw hf _
    (hσ₂ s (lt_of_le_of_lt (le_max_right _ _) hs) g hg haar hf A w hw)

end Langlands.Global.GeneralLinearResidual
