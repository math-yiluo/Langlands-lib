import Langlands.Ngo.Hitchin.PicardReductionGeometry
import Langlands.Ngo.Hitchin.ReductionDescent
import Langlands.GroupScheme.Rational.FppfQuotientAction
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent
import Langlands.GroupScheme.FieldSeparatedProof

/-! # Geometry of a projection whose kernel is covered by the marking group -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.AbelianScheme
open Langlands.AlgebraicGeometry.SchemeFiberGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Ngo.Hitchin.Framing

variable {k : Type u} [Field k] [IsAlgClosed k] {G H M : GroupScheme (Spec (.of k))}

/-- The dimensions on different components agree by composition with the
structure map and uniformity of both absolute dimensions. -/
theorem uniform (f : G ⟶ H) (hG : Smooth G.X.hom) (hH : Smooth H.X.hom)
    (hf : Smooth f.hom.hom.left) :
    ∃ n : ℕ, SmoothOfRelativeDimension n f.hom.hom.left := by
  obtain ⟨g,hg⟩ := PicardKernelComparison.uniform_dimension G hG
  obtain ⟨h,hh⟩ := PicardKernelComparison.uniform_dimension H hH
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  refine ⟨g - h, ?_⟩
  apply IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension.{u} (g - h))
    (componentOpenCover G.X.left)
  intro c
  let i := componentι G.X.left c
  obtain ⟨m,hm⟩ := smoothConnectedRelativeDimension _ _ (i ≫ f.hom.hom.left)
    inferInstance inferInstance
  have hm' : SmoothOfRelativeDimension (m + h) (i ≫ G.X.hom) := by
    have hcomp : SmoothOfRelativeDimension (m + h) ((i ≫ f.hom.hom.left) ≫ H.X.hom) :=
      inferInstance
    rwa [Category.assoc, Over.w] at hcomp
  have hg' : SmoothOfRelativeDimension g (i ≫ G.X.hom) := by
    simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + g) (i ≫ G.X.hom))
  have hdim := RelativeRoot.relativeDimension_eq _ hm' hg'
  have : g - h = m := by omega
  rw [this]
  exact hm

/-- The kernel of a locally surjective marking map is allowed to be nontrivial.
Local constancy of its points suffices to descend the projection geometry. -/
theorem projection_geometry (f : G ⟶ H) (q : M ⟶ kernel f)
    (hG : Smooth G.X.hom) (hH : Smooth H.X.hom)
    (hM : Smooth M.X.hom) (ha : IsAffineHom M.X.hom)
    (hf : CategoryTheory.Presheaf.IsLocallySurjective (Scheme.fppfTopology.over _)
      ((schemeYoneda _).map f.hom.hom))
    (hq : CategoryTheory.Presheaf.IsLocallySurjective (Scheme.fppfTopology.over _)
      ((schemeYoneda _).map q.hom.hom))
    (hc : ReductionDescent.LocallyConstantPoints (kernel q).X) :
    IsAffineHom f.hom.hom.left ∧ (∃ n : ℕ, SmoothOfRelativeDimension n f.hom.hom.left) ∧
      Etale q.hom.hom.left := by
  have hs : IsSeparated (kernel f).X.hom := fieldSeparated k (kernel f)
  have : IsAffineHom (kernel q).X.hom := by
    rw [← Over.w (kernelι q).hom.hom]
    infer_instance
  have : LocallyOfFiniteType (kernel q).X.hom := by
    rw [← Over.w (kernelι q).hom.hom]
    infer_instance
  obtain ⟨hfin,het⟩ := hc.finiteEtale
  obtain ⟨hfin',het',hsur⟩ := ReductionDescent.finite_etale q hq hfin het
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have : IsAffine (kernel f).X.left :=
    FiniteLocallyFreeQuotient.isAffine_of_finite_flat_surjective q.hom.hom.left
  have : Smooth (q.hom.hom.left ≫ (kernel f).X.hom) := by rw [Over.w]; exact hM
  have hm := smooth_of_smooth_of_surjective_of_smooth_comp q.hom.hom.left (kernel f).X.hom
  exact ⟨ReductionDescent.of_kernel f hf @IsAffineHom inferInstance,
    uniform f hG hH (ReductionDescent.of_kernel f hf @Smooth hm), het'⟩

end Langlands.Ngo.Hitchin.Framing
