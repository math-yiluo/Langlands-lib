import Langlands.Global.GeneralLinearResidualBlockSwapStandardIntegral
import Langlands.Global.GeneralLinearResidualBlockSwapSemilocalFubini

/-! # The block-swap intertwining integral through local integrals at finitely many places

On the line `s λ₁`, the standard block-swap intertwining integral of a spherical cuspidal-pair
section at a point integral outside a finite set `S` of finite places is the partial pair
Euler-product quotient times the integral, over the adelic matrices integral at every finite
place, of the semilocal integral of the ordinary twisted kernel: the integral over the families
of local matrices at the places of `S`. See the paired Markdown. -/

noncomputable section

open MeasureTheory NumberField
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Global.AdelicGroupPoints

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u uQ

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairEisenstein CuspidalPairEisenstein.OpenCellExhaustion
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open FiniteAdelicGL (localIntegral)
open RankinSelbergGlobal (rectangleMeasure)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => r + t + 2
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)
local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "LocalMat" v:max =>
  Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)

private local instance : MeasurableSpace Mat := borel Mat
private local instance : BorelSpace Mat := ⟨rfl⟩
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)
private local instance (v : FinitePlace F) : SecondCountableTopology (LocalMat v) :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
private local instance (v : FinitePlace F) : LocallyCompactSpace (LocalMat v) :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
private local instance (v : FinitePlace F) : SigmaFinite (localBlockSwapMeasure r t v) := by
  unfold localBlockSwapMeasure
  infer_instance

variable (r t) in
/-- The semilocal block-swap integral at `S` of the ordinary twisted kernel of `φ` at the
parameter `s` and the point `g`, based at the adelic matrix `Z`: the integral of the kernel at
`Σ_{v ∈ S} localMatrix v (X v) + Z` over the families `X` of local `(t + 1) × (r + 1)` matrices
at the places of `S`, for the product of the measures `localBlockSwapMeasure r t v`. -/
def blockSwapSemilocalIntegral (S : Finset (FinitePlace F)) (φ : AdelicGL F N → ℂ) (s : ℂ)
    (g : AdelicGL F N) (Z : Mat) : ℂ :=
  ∫ X, blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z)
    ∂Measure.pi fun v : S => localBlockSwapMeasure r t v.1

/-- On a right half-plane, the standard block-swap integral of the transported section on the
line `s λ₁` at a point integral outside `S` with measurable integrable kernel is the partial pair
Euler-product quotient times the integral, over the matrices integral at every finite place, of
the semilocal integral at `S`; the semilocal integrands are integrable almost everywhere. -/
theorem blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul_semilocal
    [CompactSpace (AdeleQuotient F)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F N → ℂ}
    {D : CuspidalSpectralPresentation.{u, uQ} T} {D' : CuspidalSpectralPresentation.{u, uQ} T'}
    {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S)
    (Dd : CuspidalSpectralPresentation.{u, uQ} (dualRealization T')) (hDd : Dd.exceptional ⊆ S)
    (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g : AdelicGroupPoints F GLG,
      (∀ w ∉ S, Oneplace.comp F N w (GeneralLinearGroupPoints.adelicHomeomorph F N g) ∈
        localIntegral F N w) →
      Measurable (blockSwapTwistedKernel φ s (GeneralLinearGroupPoints.adelicHomeomorph F N g)) →
      Integrable (blockSwapTwistedKernel φ s (GeneralLinearGroupPoints.adelicHomeomorph F N g))
        (rectangleMeasure F (t + 1) (r + 1)) →
      (∀ᵐ Z ∂(rectangleMeasure F (t + 1) (r + 1)).restrict (integralOutside F r t ∅),
        Integrable (fun X => blockSwapTwistedKernel φ s
            (GeneralLinearGroupPoints.adelicHomeomorph F N g) (localMatricesHom r t S X + Z))
          (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)) ∧
      blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ)
          (s • lineParameter F r t) g =
        partialBlockSwapScalar D D' hD hD' s *
          ∫ Z in integralOutside F r t ∅,
            blockSwapSemilocalIntegral r t S φ s
              (GeneralLinearGroupPoints.adelicHomeomorph F N g) Z
              ∂rectangleMeasure F (t + 1) (r + 1) := by
  obtain ⟨σ, hσ⟩ :=
    blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul hD hD' Dd hDd hφ hsph
  refine ⟨σ, fun s hs g hg hm hi => ?_⟩
  let _ : (rectangleMeasure F (t + 1) (r + 1)).IsAddLeftInvariant := inferInstanceAs
    (rectangleMeasure F (t + 1) (r + 1)).IsAddLeftInvariant
  obtain ⟨hae, heq⟩ := setIntegral_integralOutside_eq_setIntegral_localMatrices
    (rectangleMeasure F (t + 1) (r + 1)) S hm hi.integrableOn
  exact ⟨hae, (hσ s hs g hg hi).trans (by rw [heq]; rfl)⟩

end Langlands.Global.GeneralLinearResidual
