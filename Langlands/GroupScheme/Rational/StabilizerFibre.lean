import Langlands.GroupScheme.StabilizerTransportProof
import Langlands.GroupScheme.Rational.Characters
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # The point topology of a stabilizer fibre -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

open Langlands.AlgebraicGeometry.PointTopology

variable {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S} (b : SchemeAction G Z)
  {R : Type u} [CommRing R] (f : Spec (CommRingCat.of R) ⟶ S)

/-- The group of points of the pullback acts on sections over the test ring. -/
@[instance_reducible] def actionAt : MulAction (rationalPoints ((GroupScheme.baseChange f).obj G))
    (Over.mk f ⟶ Z) where
  smul g x := b.act (baseChangeBasePointsEquiv f G g) x
  one_smul x := by
    change b.act (baseChangeBasePointsEquiv f G 1) x = x
    rw [map_one, b.act_one]
  mul_smul g h x := by
    change b.act (baseChangeBasePointsEquiv f G (g * h)) x = _
    rw [map_mul, b.act_mul]
    rfl

variable {f} (x : Over.mk f ⟶ Z)

theorem mem_range_at (g : rationalPoints ((GroupScheme.baseChange f).obj G)) :
    g ∈ (SubgroupFunctor.range (fibreInclusion b x)).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of R)))) ↔ b.act (baseChangeBasePointsEquiv f G g) x = x := by
  let U := Over.mk (𝟙 (Spec (CommRingCat.of R)))
  let e : Over.mk f ≅ (Over.map f).obj U := Over.isoMk (Iso.refl _) (by simp [U])
  have he : e.hom ≫ basePoint (Z := Over.mk f) U = 𝟙 (Over.mk f) := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  have hex : e.hom ≫ basePoint (Z := Over.mk f) U ≫ x = x := by
    rw [← Category.assoc, he, Category.id_comp]
  rw [mem_range_fibreInclusion_iff, ← cancel_epi e.hom, SchemeAction.naturality, hex]
  rfl

variable [IsSeparated Z.hom] {J : GroupScheme (Spec (CommRingCat.of R))}
  (j : J ≅ fibreGroup b x)

/-- A model of the stabilizer fibre has the actual group-theoretic stabilizer as
its group of rational points. -/
def fibreStabilizerEquiv :
    letI := actionAt b f
    rationalPoints J ≃* MulAction.stabilizer (rationalPoints ((GroupScheme.baseChange f).obj G)) x := by
  let := actionAt b f
  have hc := IsClosedSubgroup.iso_comp j (isClosedSubgroup_fibreInclusion b x)
  have hr : (SubgroupFunctor.range (fibreInclusion b x)).IsRepresentedBy
      (j.hom ≫ fibreInclusion b x) := ⟨hc.mono_overHom, SubgroupFunctor.range_iso_comp _ _⟩
  exact (hr.pointsEquiv (Over.mk (𝟙 (Spec (CommRingCat.of R))))).trans
    (MulEquiv.subgroupCongr (Subgroup.ext (mem_range_at b x)))

@[simp] theorem fibreStabilizerEquiv_val (p : rationalPoints J) :
    (fibreStabilizerEquiv b x j p).val = rationalPoints.map (j.hom ≫ fibreInclusion b x) p := rfl

variable [TopologicalSpace R] [IsAffine ((GroupScheme.baseChange f).obj G).X.left]
  [IsAffine J.X.left]

local instance : TopologicalSpace (rationalPoints ((GroupScheme.baseChange f).obj G)) :=
  rationalPointTopology R ((GroupScheme.baseChange f).obj G).X
local instance : TopologicalSpace (rationalPoints J) := rationalPointTopology R J.X

/-- With the affine point topology the stabilizer identification is a homeomorphism. -/
def fibreStabilizerHomeomorph :
    letI := actionAt b f
    rationalPoints J ≃ₜ* MulAction.stabilizer (rationalPoints ((GroupScheme.baseChange f).obj G)) x := by
  let := actionAt b f
  have : IsClosedImmersion (j.hom ≫ fibreInclusion b x).hom.hom.left :=
    IsClosedSubgroup.iso_comp j (isClosedSubgroup_fibreInclusion b x)
  have : IsAffine ((GroupScheme.baseChange (Over.mk f).hom).obj G).X.left :=
    (inferInstance : IsAffine ((GroupScheme.baseChange f).obj G).X.left)
  let e := fibreStabilizerEquiv b x j
  have he : IsInducing e := IsInducing.subtypeVal.of_comp_iff.mp
    (isEmbedding_rationalPointMap R (j.hom ≫ fibreInclusion b x).hom.hom).isInducing
  exact { e, e.toEquiv.toHomeomorphOfIsInducing he with }

@[simp] theorem fibreStabilizerHomeomorph_val (p : rationalPoints J) :
    (fibreStabilizerHomeomorph b x j p).val = rationalPoints.map (j.hom ≫ fibreInclusion b x) p := rfl

/-- Over a Hausdorff ring the stabilizer is closed in the ambient point topology. -/
theorem isClosed_stabilizer_at [T2Space R] :
    letI := actionAt b f
    IsClosed (MulAction.stabilizer (rationalPoints ((GroupScheme.baseChange f).obj G)) x :
      Set (rationalPoints ((GroupScheme.baseChange f).obj G))) := by
  let := actionAt b f
  have hc := isClosedSubgroup_fibreInclusion b x
  have hr : (SubgroupFunctor.range (fibreInclusion b x)).IsRepresentedBy
      (fibreInclusion b x) := ⟨hc.mono_overHom, rfl⟩
  have : IsAffine ((GroupScheme.baseChange (Over.mk f).hom).obj G).X.left :=
    (inferInstance : IsAffine ((GroupScheme.baseChange f).obj G).X.left)
  have heq : MulAction.stabilizer (rationalPoints ((GroupScheme.baseChange f).obj G)) x =
      (SubgroupFunctor.range (fibreInclusion b x)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of R)))) := (Subgroup.ext (mem_range_at b x)).symm
  rw [heq]
  exact isClosed_rationalPoint_subgroup R _ _ hr hc

end Langlands.GroupScheme.ActionStabilizer
