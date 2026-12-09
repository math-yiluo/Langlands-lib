import Langlands.AlgebraicGeometry.ProjectiveSpace.RationalCoordinates
import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticTwist
import Langlands.GroupScheme.Absolute.FiniteIndexQuotientProperProof

/-! # Hyperplane incidence for complex projective points -/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.ProjectiveSpace
open Stacks.ProjectiveCohomology

namespace Langlands.Cohomology.ArtinComparison

local notation "P" n => complexProjectiveSpace n complexBasePoint

private abbrev rationalProjectivePoint (n : ℕ) (x : complexPoints (P n)) :
    Spec (CommRingCat.of ℂ) ⟶ Langlands.AlgebraicGeometry.ProjectiveSpace ℂ n :=
  ((rationalPointEquiv ℂ (P n)).symm x).left ≫ (projModelIso ℂ n).inv

set_option backward.isDefEq.respectTransparency false in
private theorem rationalProjectivePoint_toSpec (n : ℕ) (x : complexPoints (P n)) :
    rationalProjectivePoint n x ≫ Langlands.AlgebraicGeometry.projectiveSpaceToSpec ℂ n = 𝟙 _ := by
  have h : (projModelIso ℂ n).hom ≫ (P n).hom =
      Langlands.AlgebraicGeometry.projectiveSpaceToSpec ℂ n :=
    projModelIso_hom_structureMorphism ℂ n
  rw [rationalProjectivePoint, ← h, Category.assoc, Iso.inv_hom_id_assoc, Over.w]
  rfl

/-- Homogeneous coordinates of a complex projective point normalized on a standard chart. -/
def complexProjectivePointCoordinates (n : ℕ) (x : complexPoints (P n)) : Fin (n + 1) → ℂ :=
  pointCoordinates n (rationalProjectivePoint n x) (rationalProjectivePoint_toSpec n x)

set_option backward.isDefEq.respectTransparency false in
/-- The range of the map on complex points is the vanishing locus of the linear form. -/
theorem mem_range_complexProjectiveHyperplane_iff {n : ℕ} (c : Fin (n + 2) → ℂ)
    (k : Fin (n + 2)) (hk : c k ≠ 0) (x : complexPoints (P (n + 1))) :
    x ∈ Set.range (complexPointMap (complexProjectiveHyperplane c k)) ↔
      eval (complexProjectivePointCoordinates (n + 1) x) (hyperplaneEquation c) = 0 := by
  let p := rationalProjectivePoint (n + 1) x
  let j := hyperplaneEmbedding c k
  let i := complexProjectiveHyperplane c k
  let b := IsLocalRing.closedPoint ℂ
  have hmem : p b ∈ Set.range j ↔
      eval (complexProjectivePointCoordinates (n + 1) x) (hyperplaneEquation c) = 0 := by
    rw [show j = hyperplaneEmbedding c k from rfl, range_hyperplaneEmbedding c k hk,
      ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    exact pointCoordinates_mem_iff (n + 1) p (rationalProjectivePoint_toSpec (n + 1) x) _
  rw [← hmem]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨rationalProjectivePoint n z b, ?_⟩
    have hp : rationalProjectivePoint (n + 1) (complexPointMap i z) =
        rationalProjectivePoint n z ≫ j := by
      change ((rationalPointEquiv ℂ (P (n + 1))).symm
        (rationalPointEquiv ℂ (P (n + 1)) ((rationalPointEquiv ℂ (P n)).symm z ≫ i))).left ≫
          (projModelIso ℂ (n + 1)).inv = _
      rw [Equiv.symm_apply_apply]
      simp only [Over.comp_left, i, complexProjectiveHyperplane, Over.homMk_left,
        rationalProjectivePoint, j, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change (rationalProjectivePoint n z ≫ j) b = _
    rw [← hp]
  · intro hx
    have hsubset : Set.range p ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z b]
      exact hx
    obtain ⟨q, hq⟩ := Langlands.GroupScheme.FiniteIndexTransfer.exists_lift_of_range_subset j p hsubset
    let r : complexBasePoint ⟶ P n := Over.homMk (q ≫ (projModelIso ℂ n).hom) (by
      rw [Category.assoc, show (projModelIso ℂ n).hom ≫ (P n).hom =
        Langlands.AlgebraicGeometry.projectiveSpaceToSpec ℂ n from projModelIso_hom_structureMorphism ℂ n]
      rw [← hyperplaneEmbedding_toSpec c k, ← Category.assoc]
      change (q ≫ j) ≫ Langlands.AlgebraicGeometry.projectiveSpaceToSpec ℂ (n + 1) = _
      rw [hq]
      exact rationalProjectivePoint_toSpec (n + 1) x)
    refine ⟨rationalPointEquiv ℂ (P n) r, ?_⟩
    change rationalPointEquiv ℂ (P (n + 1)) (r ≫ i) = x
    rw [← (rationalPointEquiv ℂ (P (n + 1))).apply_symm_apply x]
    congr 1
    apply Over.OverMorphism.ext
    change (q ≫ (projModelIso ℂ n).hom) ≫ (projModelIso ℂ n).inv ≫ j ≫
      (projModelIso ℂ (n + 1)).hom = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc q, hq]
    simp only [p, rationalProjectivePoint, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Every point of positive-dimensional complex projective space lies on a hyperplane
with a nonzero coefficient at the eliminated coordinate. -/
def ProjectiveHyperplaneAnalyticIncidenceStatement : Prop :=
  ∀ (n : ℕ) (x : complexPoints (P (n + 1))),
    ∃ (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)),
      c k ≠ 0 ∧ x ∈ Set.range (complexPointMap (complexProjectiveHyperplane c k))

set_option backward.isDefEq.respectTransparency false in
theorem projectiveHyperplaneAnalyticIncidence : ProjectiveHyperplaneAnalyticIncidenceStatement := by
  classical
  intro n x
  let p := rationalProjectivePoint (n + 1) x
  let j := pointChartIndex (n + 1) p (rationalProjectivePoint_toSpec (n + 1) x)
  obtain ⟨k, hkj⟩ := exists_ne j
  let v := complexProjectivePointCoordinates (n + 1) x
  have hj : v j = 1 := pointCoordinates_index (n + 1) p (rationalProjectivePoint_toSpec (n + 1) x)
  let c : Fin (n + 2) → ℂ := fun l => (if l = k then 1 else 0) - (if l = j then v k else 0)
  have hk : c k ≠ 0 := by simp [c, hkj]
  refine ⟨c, k, hk, (mem_range_complexProjectiveHyperplane_iff c k hk x).2 ?_⟩
  change eval v (hyperplaneEquation c) = 0
  have he : eval v (hyperplaneEquation c) = ∑ l, c l * v l := by
    simp [hyperplaneEquation_coe]
  rw [he]
  simp [c, sub_mul, Finset.sum_sub_distrib, ite_mul, hj]

end Langlands.Cohomology.ArtinComparison
