import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeKernels
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeQuotient
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraization
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraization

/-! # Proper GAGA for vector bundles from Theorem A and algebraicity of morphisms -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

section Analytic

variable {R : Over (Spec (.of ℂ))}

set_option backward.isDefEq.respectTransparency.types false in
/-- Analytification preserves finite local freeness. -/
theorem IsFiniteLocallyFreeModule.analytification {E : R.left.Modules}
    (hE : IsFiniteLocallyFreeModule E) :
    IsFiniteLocallyFreeModule ((complexModuleAnalytification R).obj E) := by
  intro x
  obtain ⟨U, hU, d, ⟨b⟩⟩ := hE (complexPointToScheme R x)
  exact ⟨(Opens.map (complexPointToScheme R)).obj U, hU, d,
    ⟨pullbackFreeOverIso (complexAnalytificationRingMap R) U b (Iso.refl _)⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
instance complexModuleAnalytification_preservesColimits :
    PreservesColimitsOfSize.{0, 0} (complexModuleAnalytification R) :=
  (pullbackPushforwardAdjunction (F := Opens.map (complexPointToScheme R))
    (J := Opens.grothendieckTopology R.left.toTopCat)
    (K := Opens.grothendieckTopology (complexPoints R))
    (complexAnalytificationRingMap R)).leftAdjoint_preservesColimits

end Analytic

/-- **Proper GAGA for vector bundles from Theorem A and algebraicity of morphisms.** If every
holomorphic vector bundle on a smooth proper complex scheme is a quotient of an analytified
algebraic vector bundle, and every morphism between analytified algebraic vector bundles is
algebraic, then every holomorphic vector bundle is the analytification of a module of finite
presentation. -/
def ProperAnalyticLocallyFreeAlgebraizationReductionStatement : Prop :=
  ProperAnalyticLocallyFreeQuotientStatement →
    ProperAnalyticLocallyFreeHomAlgebraizationStatement →
      ProperAnalyticLocallyFreeAlgebraizationStatement

theorem properAnalyticLocallyFreeAlgebraizationReduction :
    ProperAnalyticLocallyFreeAlgebraizationReductionStatement := by
  intro hQ hH R _ _ M hM
  obtain ⟨E, p, hE, hp⟩ := hQ R M hM
  obtain ⟨E', q, hE', hq⟩ :=
    hQ R (kernel p ⊞ M) (IsFiniteLocallyFreeModule.kernel_biprod p hE.analytification hM)
  obtain ⟨φ, hφ⟩ := hH R E' E hE' hE ((q ≫ biprod.fst) ≫ kernel.ι p)
  refine ⟨cokernel φ, hE'.isFinitePresentation_cokernel φ hE, ⟨?_⟩⟩
  exact PreservesCokernel.iso (complexModuleAnalytification R) φ ≪≫ cokernelIsoOfEq hφ ≪≫
    cokernelEpiComp (q ≫ biprod.fst) (kernel.ι p) ≪≫
    (cokernelIsCokernel (kernel.ι p)).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel (KernelFork.ofι _ (kernel.condition p)) (kernelIsKernel p))

end Langlands.Cohomology.ArtinComparison
