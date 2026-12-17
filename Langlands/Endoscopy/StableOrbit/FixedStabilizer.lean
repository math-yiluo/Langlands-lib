import Langlands.GroupScheme.Rational.FixedTopology
import Langlands.GroupScheme.Rational.StabilizerFibre
import Langlands.GroupScheme.FieldPoints
import Langlands.Endoscopy.StableOrbit
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Stabilizers in a Galois-fixed group of points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology MulAction
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.StableOrbit

open Langlands.GroupScheme GaloisPointComparison GaloisCocycle ActionStabilizer
open Langlands.AlgebraicGeometry.PointTopology TwistedConjugacy QuotientIntegration

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L]
  {G : GroupScheme (Spec (CommRingCat.of k))} {Z : Over (Spec (CommRingCat.of k))}
  (b : SchemeAction G Z)

/-- Galois acts on sections by change of test. -/
@[instance_reducible] def galoisOnSections (Z : Over (Spec (CommRingCat.of k))) :
    MulAction (L ≃ₐ[k] L) (cover k L ⟶ Z) where
  smul σ y := arrow k L σ ≫ y
  one_smul y := by change arrow k L 1 ≫ y = y; rw [arrow_one, Category.id_comp]
  mul_smul σ τ y := by
    change arrow k L (σ * τ) ≫ y = arrow k L σ ≫ arrow k L τ ≫ y
    rw [arrow_mul, Category.assoc]

/-- Action on coefficient points, before taking fixed subgroups. -/
@[instance_reducible] def actionOnSections :
    MulAction (G.affinePoints (CommAlgCat.of k L)) (cover k L ⟶ Z) where
  smul := b.act
  one_smul := b.act_one
  mul_smul := b.act_mul

theorem galoisOnSections_distrib :
    letI := galoisOnSections L Z
    letI := actionOnSections L b
    SMulDistribClass (L ≃ₐ[k] L) (G.affinePoints (CommAlgCat.of k L)) (cover k L ⟶ Z) := by
  let := galoisOnSections L Z
  let := actionOnSections L b
  exact ⟨fun σ g y => b.naturality (arrow k L σ) g y⟩

variable (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)

/-- The projection from the Galois test to the base test. -/
def sectionProjection (k : Type u) [Field k] [Algebra k L] :
    cover k L ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
  Over.homMk (baseMap k L) (Category.comp_id (baseMap k L))

/-- The Galois-fixed section obtained by extending a rational point. -/
def fixedSection :
    letI := galoisOnSections L Z
    fixedPoints (L ≃ₐ[k] L) (cover k L ⟶ Z) := by
  let := galoisOnSections L Z
  refine ⟨sectionProjection L k ≫ x, fun σ => ?_⟩
  change arrow k L σ ≫ sectionProjection L k ≫ x = _
  have he : arrow k L σ ≫ sectionProjection L k = sectionProjection L k := by
    apply Over.OverMorphism.ext
    exact Over.w (arrow k L σ)
  rw [← Category.assoc, he]

private abbrev groundGroup (G : GroupScheme (Spec (CommRingCat.of k))) :=
  (GroupScheme.baseChange (𝟙 (Spec (CommRingCat.of k)))).obj G

section Topological

variable [TopologicalSpace k] [TopologicalSpace L] [IsAffine G.X.left]

local instance coefficientTopology : TopologicalSpace (G.affinePoints (CommAlgCat.of k L)) :=
  G.affinePointsTopologicalSpace _
local instance groundTopology : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X


private instance affineGroundGroup : IsAffine (groundGroup G).X.left := by
  change IsAffine (Limits.pullback G.X.hom (𝟙 _))
  infer_instance

private def groundHomeomorph (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] :
    rationalPoints (groundGroup G) ≃ₜ* rationalPoints G := by
  let e := baseChangeBasePointsEquiv (𝟙 (Spec (CommRingCat.of k))) G
  have he : (e : rationalPoints (groundGroup G) → rationalPoints G) =
      rationalPoints.map (baseChangeIdIso G).hom := by
    funext p
    apply Over.OverMorphism.ext
    rw [baseChangeBasePointsEquiv_left, rationalPoints.map_apply, Over.comp_left,
      baseChangeIdIso_hom_left]
  have hi : IsInducing e := by
    rw [he]
    have : IsIso (baseChangeIdIso G).hom.hom.hom.left :=
      Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (baseChangeIdIso G).hom
    exact (isEmbedding_rationalPointMap k (baseChangeIdIso G).hom.hom.hom).isInducing
  exact { e, e.toEquiv.toHomeomorphOfIsInducing hi with }

variable [IsGalois k L] (h : IsInducing (algebraMap k L))

private def toFixed (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] :
    rationalPoints (groundGroup G) ≃ₜ* fixedGroup (L ≃ₐ[k] L) (G.affinePoints (CommAlgCat.of k L)) :=
  (groundHomeomorph G).trans (GaloisPoint.rationalFixedHomeomorph k L G h)

private theorem toFixed_val (g : rationalPoints (groundGroup G)) :
    (toFixed L h G g).val = sectionProjection L k ≫ baseChangeBasePointsEquiv (𝟙 _) G g := by
  change GaloisPoint.extend k L G (rationalCoeffEquiv k G
    (baseChangeBasePointsEquiv (𝟙 _) G g)) = _
  apply Over.OverMorphism.ext
  change baseMap k L ≫ (rationalCoeffEquiv k G (baseChangeBasePointsEquiv (𝟙 _) G g)).left = _
  rw [rationalCoeffEquiv_left]
  rfl

private theorem fixed_mem_iff (g : rationalPoints (groundGroup G)) :
    letI := galoisOnSections L Z
    letI := actionOnSections L b
    letI := actionAt b (𝟙 (Spec (CommRingCat.of k)))
    toFixed L h G g ∈ stabilizer (fixedGroup (L ≃ₐ[k] L) (G.affinePoints (CommAlgCat.of k L)))
      (fixedSection L x).val ↔ g ∈ stabilizer (rationalPoints (groundGroup G)) x := by
  change b.act (toFixed L h G g).val (sectionProjection L k ≫ x) = sectionProjection L k ≫ x ↔
    b.act (baseChangeBasePointsEquiv (𝟙 _) G g) x = x
  have : Epi (sectionProjection L k) := by
    have := FieldPoints.effectiveEpi_specMap k L
    have : Epi (sectionProjection L k).left := inferInstanceAs (Epi (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    exact Over.epi_of_epi_left _
  rw [toFixed_val, ← b.naturality, cancel_epi]

variable [IsSeparated Z.hom] {J : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine J.X.left] (j : J ≅ fibreGroup b x)

/-- Rational points of a model of the stabilizer fibre identify, with their topology,
with the stabilizer of the extended section inside the Galois-fixed group. -/
def fixedStabilizerHomeomorph :
    letI := galoisOnSections L Z
    letI := actionOnSections L b
    rationalPoints J ≃ₜ* stabilizer (fixedGroup (L ≃ₐ[k] L) (G.affinePoints (CommAlgCat.of k L)))
      (fixedSection L x).val := by
  let := galoisOnSections L Z
  let := actionOnSections L b
  let := actionAt b (𝟙 (Spec (CommRingCat.of k)))
  exact (fibreStabilizerHomeomorph b x j).trans
    (subgroupContinuousMulEquiv (toFixed L h G) _ _ (fixed_mem_iff L b x h))

theorem fixedStabilizerHomeomorph_val (p : rationalPoints J) :
    (fixedStabilizerHomeomorph L b x h j p).val.val =
      sectionProjection L k ≫ baseChangeBasePointsEquiv (𝟙 _) G
        (rationalPoints.map (j.hom ≫ fibreInclusion b x) p) :=
  toFixed_val L h _

omit [IsGalois k L] [TopologicalSpace k] in
/-- The geometric stabilizer is closed for the coefficient topology. -/
theorem isClosed_coefficient_stabilizer [T2Space L] [IsTopologicalRing L]
    (y : cover k L ⟶ Z) :
    letI := actionOnSections L b
    IsClosed (stabilizer (G.affinePoints (CommAlgCat.of k L)) y :
      Set (G.affinePoints (CommAlgCat.of k L))) := by
  let := actionOnSections L b
  let : IsAffine (baseChanged k L G).X.left := by
    change IsAffine (Limits.pullback G.X.hom (baseMap k L))
    infer_instance
  let e := baseChangeCoeffContinuousMulEquiv k L G
  apply e.toHomeomorph.isClosed_preimage.mp
  exact isClosed_stabilizer_at b (f := baseMap k L) y

end Topological

variable [IsSeparated Z.hom] {J : GroupScheme (Spec (CommRingCat.of k))}
  (j : J ≅ fibreGroup b x)

private def coverIso (k : Type u) [Field k] [Algebra k L] :
    cover k L ≅ (Over.map (𝟙 (Spec (CommRingCat.of k)))).obj (cover k L) :=
  Over.isoMk (Iso.refl _) (by simp; exact Category.comp_id _)

private def projection (G : GroupScheme (Spec (CommRingCat.of k))) :
    (cover k L ⟶ (groundGroup G).X) ≃* G.affinePoints (CommAlgCat.of k L) :=
  (baseChangePointsEquiv (𝟙 (Spec (CommRingCat.of k))) G (cover k L)).trans
    (G.points.mapIso (coverIso L k).op).groupIsoToMulEquiv

omit [IsSeparated Z.hom] in
private theorem projection_eq (g : cover k L ⟶ (groundGroup G).X) :
    projection L G g = g ≫ (baseChangeIdIso G).hom.hom.hom := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, baseChangeIdIso_hom_left]
  exact Category.id_comp _

omit [IsSeparated Z.hom] in
private theorem projection_mem (g : cover k L ⟶ (groundGroup G).X) :
    letI := galoisOnSections L Z
    letI := actionOnSections L b
    projection L G g ∈ isotropy (G.affinePoints (CommAlgCat.of k L)) (fixedSection L x) ↔
      g ∈ (SubgroupFunctor.range (fibreInclusion b x)).carrier (cover k L) := by
  let T := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  have he : (coverIso L k).hom ≫ basePoint (Z := T) (cover k L) = sectionProjection L k := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  have hex : (coverIso L k).hom ≫ basePoint (Z := T) (cover k L) ≫ x = sectionProjection L k ≫ x := by
    rw [← Category.assoc, he]
  rw [mem_range_fibreInclusion_iff, ← cancel_epi (coverIso L k).hom, b.naturality, hex]
  rfl

/-- On the extension field, all points of the stabilizer model correspond to
geometric stabilizer elements. No Galois or topological assumption is needed. -/
def coefficientStabilizerEquiv :
    letI := galoisOnSections L Z
    letI := actionOnSections L b
    J.affinePoints (CommAlgCat.of k L) ≃*
      isotropy (G.affinePoints (CommAlgCat.of k L)) (fixedSection L x) := by
  let := galoisOnSections L Z
  let := actionOnSections L b
  have hc := IsClosedSubgroup.iso_comp j (isClosedSubgroup_fibreInclusion b x)
  have hr : (SubgroupFunctor.range (fibreInclusion b x)).IsRepresentedBy
      (j.hom ≫ fibreInclusion b x) := ⟨hc.mono_overHom, SubgroupFunctor.range_iso_comp _ _⟩
  refine (hr.pointsEquiv (cover k L)).trans
    (((projection L G).subgroupMap _).trans (MulEquiv.subgroupCongr ?_))
  ext a
  obtain ⟨g, rfl⟩ := (projection L G).surjective a
  exact (Subgroup.mem_map_iff_mem (projection L G).injective).trans (projection_mem L b x g).symm

theorem coefficientStabilizerEquiv_val (p : J.affinePoints (CommAlgCat.of k L)) :
    (coefficientStabilizerEquiv L b x j p).val =
      (p ≫ (j.hom ≫ fibreInclusion b x).hom.hom) ≫ (baseChangeIdIso G).hom.hom.hom :=
  projection_eq L _

theorem coefficientStabilizerEquiv_conjugate (σ : L ≃ₐ[k] L)
    (p : J.affinePoints (CommAlgCat.of k L)) :
    letI := galoisOnSections L Z
    letI := actionOnSections L b
    (coefficientStabilizerEquiv L b x j (σ • p)).val = σ • (coefficientStabilizerEquiv L b x j p).val := by
  change _ = arrow k L σ ≫ (coefficientStabilizerEquiv L b x j p).val
  rw [coefficientStabilizerEquiv_val, coefficientStabilizerEquiv_val, Category.assoc,
    Category.assoc]
  exact Category.assoc _ _ _

include j in
theorem commute_isotropy [IsCommMonObj J.X] :
    letI := galoisOnSections L Z
    letI := actionOnSections L b
    ∀ a d : isotropy (G.affinePoints (CommAlgCat.of k L)) (fixedSection L x), Commute a d := by
  intro a d
  let e := coefficientStabilizerEquiv L b x j
  obtain ⟨r, rfl⟩ := e.surjective a
  obtain ⟨s, rfl⟩ := e.surjective d
  exact (Commute.all r s).map e

variable [TopologicalSpace k] [TopologicalSpace L] [IsAffine G.X.left] [IsAffine J.X.left]
  [IsGalois k L] (h : IsInducing (algebraMap k L))

/-- Extending a rational point before applying the geometric stabilizer map gives
exactly the image obtained by identifying the rational stabilizer first. -/
theorem coefficientStabilizerEquiv_extend (p : rationalPoints J) :
    (coefficientStabilizerEquiv L b x j
      (GaloisPoint.extend k L J (rationalCoeffEquiv k J p))).val =
      (fixedStabilizerHomeomorph L b x h j p).val.val := by
  rw [coefficientStabilizerEquiv_val, fixedStabilizerHomeomorph_val]
  apply Over.OverMorphism.ext
  rw [Over.comp_left, baseChangeIdIso_hom_left, Over.comp_left,
    Over.comp_left, baseChangeBasePointsEquiv_left, rationalPoints.map_apply, Over.comp_left]
  have he : (GaloisPoint.extend k L J (rationalCoeffEquiv k J p)).left = baseMap k L ≫ p.left := by
    change baseMap k L ≫ (rationalCoeffEquiv k J p).left = _
    rw [rationalCoeffEquiv_left]
  rw [he]
  rfl

end Langlands.Endoscopy.StableOrbit
