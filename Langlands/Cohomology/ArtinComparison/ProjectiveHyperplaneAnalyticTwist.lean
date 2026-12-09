import Langlands.AlgebraicGeometry.ProjectiveSpace.HyperplaneEmbedding
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwisting
import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneIsProjectiveSpace
import StacksFrontier.AlgebraicGeometry.TwistChartLocality.ChartGamma
import StacksFrontier.AlgebraicGeometry.TwistFlatness.Polynomial

/-! # Restriction of analytic projective twists to a hyperplane -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry.ProjectiveSpace
open Stacks.Ample Stacks.AmpleProjectiveImmersion
open Stacks.ProjectiveCohomology

namespace Langlands.Cohomology.ArtinComparison

local notation "P" n => complexProjectiveSpace n complexBasePoint

private abbrev polyTwist (n : ℕ) (d : ℤ) : (Langlands.AlgebraicGeometry.ProjectiveSpace ℂ n).Modules :=
  ProjectiveSpectrum.Proj.twistingSheaf (Langlands.AlgebraicGeometry.projectiveSpaceGrading ℂ n) d

private abbrev algebraicTwist (n : ℕ) (d : ℤ) : (P n).left.Modules :=
  tensorPowModule (projectiveSpaceOver n complexBasePoint.left)
    (projectiveSpaceTwistingSheaf n complexBasePoint.left) d

private theorem modelIso_toSpec (n : ℕ) :
    (projModelIso ℂ n).hom ≫ (P n).hom = Langlands.AlgebraicGeometry.projectiveSpaceToSpec ℂ n := by
  simp only [complexProjectiveSpace, Over.mk_hom, complexBasePoint]
  exact projModelIso_hom_structureMorphism ℂ n

set_option backward.isDefEq.respectTransparency false in
/-- The projective hyperplane embedding in the base-change model of complex projective space. -/
def complexProjectiveHyperplane {n : ℕ} (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)) :
    (P n) ⟶ (P (n + 1)) :=
  Over.homMk ((projModelIso ℂ n).inv ≫ hyperplaneEmbedding c k ≫ (projModelIso ℂ (n + 1)).hom) (by
    simp only [Category.assoc, modelIso_toSpec, hyperplaneEmbedding_toSpec]
    rw [← modelIso_toSpec n, Iso.inv_hom_id_assoc])

set_option backward.isDefEq.respectTransparency false in
instance isClosedImmersion_complexProjectiveHyperplane {n : ℕ}
    (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)) :
    IsClosedImmersion (complexProjectiveHyperplane c k).left := by
  change IsClosedImmersion
    ((projModelIso ℂ n).inv ≫ hyperplaneEmbedding c k ≫ (projModelIso ℂ (n + 1)).hom)
  exact IsClosedImmersion.comp _ (hyperplaneEmbedding c k ≫ (projModelIso ℂ (n + 1)).hom)

private def modelTwistIso (n : ℕ) (d : ℤ) :
    algebraicTwist n d ≅ (Scheme.Modules.pullback (projModelIso ℂ n).inv).obj (polyTwist n d) :=
  Stacks.AlgebraicGeometry.ProjTwistTensorPow.tensorPowModuleProjectiveTwistIso n
      complexBasePoint.left d ≪≫
    (nonempty_projectiveTwistingSheaf_iso_pullback_projModelIso_inv ℂ n d
      (Stacks.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport ℂ n d)).some

private def polyTwistPullbackIso {n : ℕ} (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)) (d : ℤ) :
    (Scheme.Modules.pullback (hyperplaneEmbedding c k)).obj (polyTwist (n + 1) d) ≅ polyTwist n d := by
  let ψ := hyperplaneGradedRestriction c k
  have hgen : Algebra.adjoin (Langlands.AlgebraicGeometry.projectiveSpaceGrading ℂ (n + 1) 0)
      (Langlands.AlgebraicGeometry.projectiveSpaceGrading ℂ (n + 1) 1 :
        Set (Langlands.AlgebraicGeometry.ProjectiveCoordinateRing ℂ (n + 1))) = ⊤ := by
    let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) ℂ) :=
      MvPolynomial.gradedAlgebra
    rw [← Subtype.range_val (s := (Langlands.AlgebraicGeometry.projectiveSpaceGrading ℂ (n + 1) 1 :
      Set (Langlands.AlgebraicGeometry.ProjectiveCoordinateRing ℂ (n + 1))))]
    exact Stacks.AlgebraicGeometry.TwistFlatness.adjoin_degree_one_homogeneousSubmodule
      (Fin (n + 2)) ℂ
  exact (Stacks.ProjectiveSpace.nonempty_pullbackTwist_projMap _ _ ψ
    (irrelevant_le_map_of_surjective ψ (hyperplaneGradedRestriction_surjectiveInDegree c k))
    (hyperplaneGradedRestriction_surjective c k) hgen d).some

set_option backward.isDefEq.respectTransparency false in
/-- Algebraic projective twists restrict along the hyperplane embedding. -/
def complexProjectiveHyperplaneAlgebraicTwistIso {n : ℕ}
    (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)) (d : ℤ) :
    (Scheme.Modules.pullback (complexProjectiveHyperplane c k).left).obj
      (algebraicTwist (n + 1) d) ≅ algebraicTwist n d := by
  let i := (complexProjectiveHyperplane c k).left
  let e := (projModelIso ℂ n).inv
  let e' := (projModelIso ℂ (n + 1)).inv
  let j := hyperplaneEmbedding c k
  have he : i ≫ e' = e ≫ j := by
    change (e ≫ j ≫ (projModelIso ℂ (n + 1)).hom) ≫ e' = e ≫ j
    simp only [Category.assoc, e', Iso.hom_inv_id, Category.comp_id]
  exact (Scheme.Modules.pullback i).mapIso (modelTwistIso (n + 1) d) ≪≫
    (Scheme.Modules.pullbackComp i e').app _ ≪≫
    (Scheme.Modules.pullbackCongr he).app _ ≪≫
    ((Scheme.Modules.pullbackComp e j).app _).symm ≪≫
    (Scheme.Modules.pullback e).mapIso (polyTwistPullbackIso c k d) ≪≫
    (modelTwistIso n d).symm

/-- Analytic projective twists restrict along the hyperplane embedding. -/
def complexProjectiveHyperplaneAnalyticTwistIso {n : ℕ}
    (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)) (d : ℤ) :
    (complexModulePullback (complexProjectiveHyperplane c k)).obj
      (complexProjectiveAnalyticTwistLine (n + 1) d) ≅ complexProjectiveAnalyticTwistLine n d :=
  ((complexModulePullbackAnalytificationIso (complexProjectiveHyperplane c k)).app
    (algebraicTwist (n + 1) d)).symm ≪≫
    (complexModuleAnalytification (P n)).mapIso
      (complexProjectiveHyperplaneAlgebraicTwistIso c k d)

/-- Every integer analytic twist restricts to the twist of the same degree on the hyperplane. -/
def ProjectiveHyperplaneAnalyticTwistStatement : Prop :=
  ∀ (n : ℕ) (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)) (d : ℤ),
    Nonempty ((complexModulePullback (complexProjectiveHyperplane c k)).obj
      (complexProjectiveAnalyticTwistLine (n + 1) d) ≅ complexProjectiveAnalyticTwistLine n d)

theorem projectiveHyperplaneAnalyticTwist : ProjectiveHyperplaneAnalyticTwistStatement :=
  fun _ c k d => ⟨complexProjectiveHyperplaneAnalyticTwistIso c k d⟩

end Langlands.Cohomology.ArtinComparison
