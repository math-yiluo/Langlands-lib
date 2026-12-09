import Langlands.Cohomology.ArtinComparison.ComplexAnalyticModuleCohomologyExact

/-! # Epimorphisms induced on analytic module cohomology -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands.Cohomology.ArtinComparison

/-- In degree `q`, a morphism induces an epimorphism on analytic module cohomology if
the kernel has zero cohomology in degree `q + 1` and the cokernel has zero cohomology in
degree `q`. -/
def ComplexAnalyticCohomologyEpiStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) (q : ℕ)
    {F G : SheafOfModules.{0} (complexHolomorphicRings Y)} (f : F ⟶ G),
    IsZero ((complexAnalyticModuleCohomology Y (q + 1)).obj (kernel f)) →
    IsZero ((complexAnalyticModuleCohomology Y q).obj (cokernel f)) →
    Epi ((complexAnalyticModuleCohomology Y q).map f)

theorem complexAnalyticCohomologyEpi : ComplexAnalyticCohomologyEpiStatement := by
  intro Y q F G f hKernel hCokernel
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{0} ℂ) (complexPoints Y))
  let := HasDerivedCategory.standard (ModuleCat.{0} ℂ)
  let E := complexAnalyticModuleToComplexSheaf Y
  let Γ := Langlands.Sheaf.CompactSupport.globalSections (X := complexPoints Y) (R := ℂ)
  let H := complexAnalyticModuleCohomology Y
  let S := ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) (by
    simp [← cancel_mono (Abelian.image.ι f)])
  let T := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  let inclusion : S ⟶ T :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := Abelian.image.ι f
      comm₁₂ := by simp [S, T]
      comm₂₃ := by simp [S, T] }
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono inclusion).2
      (ShortComplex.exact_kernel f))
    inferInstance inferInstance
  let Q := ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition _)
  have hQ : Q.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  have : PreservesFiniteLimits E := Functor.preservesFiniteLimits_of_preservesHomology E
  have : PreservesFiniteColimits E := Functor.preservesFiniteColimits_of_preservesHomology E
  have hToImage : Epi ((H q).map (Abelian.factorThruImage f)) :=
    (DerivedPlus.rightDerived_exact₃ Γ (hS.map_of_exact E) q (q + 1) rfl).epi_f
      (hKernel.eq_of_tgt _ _)
  have hFromImage : Epi ((H q).map (Abelian.image.ι f)) :=
    (DerivedPlus.rightDerived_exact₂ Γ (hQ.map_of_exact E) q).epi_f
      (hCokernel.eq_of_tgt _ _)
  change Epi ((H q).map f)
  rw [← Abelian.image.fac f, Functor.map_comp]
  infer_instance

end Langlands.Cohomology.ArtinComparison
