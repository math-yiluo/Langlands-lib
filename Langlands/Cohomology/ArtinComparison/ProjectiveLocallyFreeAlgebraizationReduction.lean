import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraizationReduction
import Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeAlgebraization
import Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeHomAlgebraization
import Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeQuotient
import StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic

/-! # Projective GAGA for vector bundles from Theorem A and algebraicity of morphisms -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands.Cohomology.ArtinComparison

/-- **Projective GAGA for vector bundles from Theorem A and algebraicity of morphisms.** If every
holomorphic vector bundle on a reduced projective complex scheme is a quotient of an analytified
algebraic vector bundle, and every morphism between analytified algebraic vector bundles on such a
scheme is algebraic, then every holomorphic vector bundle on such a scheme is the analytification
of a coherent algebraic module. -/
def ProjectiveAnalyticLocallyFreeAlgebraizationReductionStatement : Prop :=
  ProjectiveAnalyticLocallyFreeQuotientStatement →
    ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement →
      ProjectiveAnalyticLocallyFreeAlgebraizationStatement

theorem projectiveAnalyticLocallyFreeAlgebraizationReduction :
    ProjectiveAnalyticLocallyFreeAlgebraizationReductionStatement := by
  intro hQ hH X _ hX M hM
  obtain ⟨E, p, hE, hp⟩ := hQ X hX M hM
  obtain ⟨E', q, hE', hq⟩ :=
    hQ X hX (kernel p ⊞ M) (IsFiniteLocallyFreeModule.kernel_biprod p hE.analytification hM)
  obtain ⟨φ, hφ⟩ := hH X hX E' E hE' hE ((q ≫ biprod.fst) ≫ kernel.ι p)
  have : IsProper X.hom := isProper_of_isProjectiveMorphism _ hX
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hqf := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation
    (cokernel φ) (hE'.isFinitePresentation_cokernel φ hE)
  refine ⟨cokernel φ,
    @Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isQuasicoherent_isFiniteType _
      (cokernel φ) _ hqf.1 hqf.2, ⟨?_⟩⟩
  exact PreservesCokernel.iso (complexModuleAnalytification X) φ ≪≫ cokernelIsoOfEq hφ ≪≫
    cokernelEpiComp (q ≫ biprod.fst) (kernel.ι p) ≪≫
    (cokernelIsCokernel (kernel.ι p)).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel (KernelFork.ofι _ (kernel.condition p)) (kernelIsKernel p))

end Langlands.Cohomology.ArtinComparison
