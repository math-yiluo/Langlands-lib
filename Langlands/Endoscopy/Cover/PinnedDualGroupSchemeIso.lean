import Langlands.Endoscopy.Cover.PinnedDualGroup
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # The group schemes of two pinned dual groups in one matrix L-group

Two pinned dual groups `D` and `D'` in the same matrix L-group `L` have closed immersions into
`GL_n` with the same complex points `L.dual`. Both group schemes are smooth over `ℂ`, hence
reduced, so their images agree on every test scheme and the two group schemes are isomorphic
over `GL_n`.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme LocalDuality TransferFactor Parameter Generic

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b b' : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W}

namespace PinnedDualGroup

/-- Over `ℂ`, the `ℂ`-valued test object is the base itself. -/
def extPointIso :
    SplitExistence.extPoint (k := ℂ) ℂ ≅ Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ 𝟙 _ = Spec.map (𝟙 (CommRingCat.of ℂ))
    rw [Spec.map_id, Category.comp_id])

/-- Equal matrices of complex points of two pinned dual groups in `L` come from equal points
of `GL_n`. -/
theorem rep_eq_of_matrix_eq (D : PinnedDualGroup P b L) (D' : PinnedDualGroup P b' L)
    {x : rationalPoints D.group} {x' : rationalPoints D'.group}
    (h : D.matrix x = D'.matrix x') :
    x ≫ D.rep.hom.hom = x' ≫ D'.rep.hom.hom := by
  apply (GeneralLinear.pointsEquiv (Fin L.n) (CommRingCat.of ℂ)
    (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))).injective
  apply Units.ext
  ext i j
  apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.injective
  exact congrArg (fun g : ComplexGL L.n => g i j) h

/-- The image of `D'` in `GL_n` lies in the image of `D` on every test scheme. -/
theorem range_rep_le (D : PinnedDualGroup P b L) (D' : PinnedDualGroup P b' L) :
    SubgroupFunctor.range D'.rep ≤ SubgroupFunctor.range D.rep := by
  have hG := D'.pinning.isConnectedReductive
  have : Smooth D'.group.X.hom := hG.smooth
  have : IsReduced D'.group.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _
      D'.group.X.hom
  apply SplitExistence.range_le_of_extPoints ℂ D.isClosedSubgroup
  intro x
  let x' : rationalPoints D'.group := extPointIso.inv ≫ x
  have hx : D'.matrix x' ∈ L.dual := by
    rw [D'.dual_eq]
    exact ⟨x', rfl⟩
  rw [D.dual_eq] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨extPointIso.hom ≫ y, ?_⟩
  have hyx := rep_eq_of_matrix_eq D D' hy
  rw [Category.assoc, hyx]
  simp only [x', Category.assoc, Iso.hom_inv_id_assoc]

/-- The isomorphism `D'.group ≅ D.group` over `GL_n` given by the common image `L.dual`. -/
def groupIso (D : PinnedDualGroup P b L) (D' : PinnedDualGroup P b' L) : D'.group ≅ D.group :=
  D'.isClosedSubgroup.sourceIsoOfRangeEq D.isClosedSubgroup
    (le_antisymm (range_rep_le D D') (range_rep_le D' D))

theorem groupIso_hom_comp_rep (D : PinnedDualGroup P b L) (D' : PinnedDualGroup P b' L) :
    (groupIso D D').hom ≫ D.rep = D'.rep :=
  IsClosedSubgroup.sourceIsoOfRangeEq_hom_comp _ _ _

/-- On complex points, `groupIso D D'` matches the matrices of `D'` with those of `D`. -/
theorem matrix_groupIso_hom (D : PinnedDualGroup P b L) (D' : PinnedDualGroup P b' L)
    (h : rationalPoints D'.group) :
    D.matrix (rationalPoints.map (groupIso D D').hom h) = D'.matrix h := by
  simp only [matrix, rationalPoints.map_apply]
  rw [MatrixRepresentation.rationalMatrix_apply, MatrixRepresentation.rationalMatrix_apply,
    Category.assoc, ← Grp.comp_hom_hom, groupIso_hom_comp_rep]

end PinnedDualGroup

end Langlands.Endoscopy.Cover
