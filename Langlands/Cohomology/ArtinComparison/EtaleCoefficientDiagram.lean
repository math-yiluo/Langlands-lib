import Langlands.Cohomology.ArtinComparison.CanonicalEtalePullback
import Langlands.Geometry.EtaleGeometricCoefficientDiagram

/-! # Classical cohomology for an étale coefficient diagram -/

noncomputable section

universe uJ vJ wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtaleGeometricDiagram
open Langlands.Cohomology.TopologicalDerivedSections (ordinaryCohomology cohomologyPullbackMap)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {J : Type uJ} [Category.{vJ} J]
  (S : J ⥤ (Over (Spec (.of ℂ)))ᵒᵖ) {R : Type} [hR : CommRing R]

set_option hygiene false in
local notation "overAt(" i ")" => (S.obj i).unop
set_option hygiene false in
local notation "schemes" => S ⋙ (Over.forget (Spec (.of ℂ))).op
set_option hygiene false in
local notation "pointsMap(" a ")" => (schemePointTopCatFunctor ℂ ℂ).map (S.map a).unop

variable [hft : ∀ i : J, LocallyOfFiniteType (overAt(i)).hom]
  (D : CoefficientDiagram R schemes)

private instance locallyOfFiniteTypeOnDiagram (i : J) :
    LocallyOfFiniteType (overAt(i)).hom := hft i

set_option hygiene false in
local notation "analytification(" i ")" => inverseImage (overAt(i)) R
set_option hygiene false in
local notation "topologicalSheaf(" i ")" => (analytification(i)).obj (D.obj i)
set_option hygiene false in
local notation "classicalH(" i "," q ")" => ordinaryCohomology (complexPoints (overAt(i))) R q

/-- The ordinary cohomology pullback on a diagram arrow, with the
analytification of the given geometric coefficient morphism. -/
def classicalCoefficientCohomologyMap (q : ℕ) {i j : J} (a : i ⟶ j)
    (ha : Etale (S.map a).unop.left) :
    (classicalH(i, q)).obj (topologicalSheaf(i)) ⟶
      (classicalH(j, q)).obj (topologicalSheaf(j)) := by
  letI : Etale (S.map a).unop.left := ha
  exact cohomologyPullbackMap R (pointsMap(a)) q
    ((classicalEtalePullbackIso (S.map a).unop R).hom.app (D.obj i) ≫
      (analytification(j)).map (D.map a))

variable [HasDerivedCategory.{wR} (ModuleCat.{0} R)]
  [hs : ∀ i : J, HasDerivedCategory.{wS} (ModuleSheaf ((schemes).obj i).unop R)]

set_option hygiene false in
local notation "comparison(" i "," q ")" => (cohomologyComparison (overAt(i)) R q).app (D.obj i)

set_option maxHeartbeats 600000 in
theorem classicalCoefficientCohomologyMap_comm (q : ℕ) {i j : J} (a : i ⟶ j)
    (ha : Etale (S.map a).unop.left) :
    (D.cohomology q).map a ≫ comparison(j, q) =
      comparison(i, q) ≫ classicalCoefficientCohomologyMap S D q a ha := by
  rw [CoefficientDiagram.cohomology_map]
  letI : HasDerivedCategory.{wS} (ModuleSheaf (overAt(i)).left R) := hs i
  exact cohomologyComparison_etalePullbackWithCoefficients
    (S.map a).unop R (hf := ha) (hY := hs j) q (D.map a)

variable (het : ∀ {i j : J} (a : i ⟶ j), Etale (S.map a).unop.left) (q : ℕ)
  (hiso : ∀ i : J, IsIso (comparison(i, q)))

/-- Ordinary cohomology of the analytified coefficient diagram. When the
canonical Artin maps are invertible, their naturality gives the functor laws
for the ordinary pullbacks. -/
def classicalCoefficientCohomology : J ⥤ ModuleCat.{0} R where
  obj i := (classicalH(i, q)).obj (topologicalSheaf(i))
  map a := classicalCoefficientCohomologyMap S D q a (het a)
  map_id i := by
    have := hiso i
    apply (cancel_epi (comparison(i, q))).mp
    rw [← classicalCoefficientCohomologyMap_comm S D q (𝟙 i) (het (𝟙 i)),
      (D.cohomology q).map_id, Category.id_comp]
    exact (Category.comp_id (comparison(i, q))).symm
  map_comp {i j k} a b := by
    have := hiso i
    apply (cancel_epi (comparison(i, q))).mp
    rw [← classicalCoefficientCohomologyMap_comm S D q (a ≫ b) (het (a ≫ b)),
      ← Category.assoc, ← classicalCoefficientCohomologyMap_comm S D q a (het a),
      Category.assoc, ← classicalCoefficientCohomologyMap_comm S D q b (het b)]
    rw [(D.cohomology q).map_comp, Category.assoc]

/-- The componentwise canonical Artin comparisons form an isomorphism on
the whole étale coefficient diagram when they are invertible at every vertex. -/
def canonicalCoefficientCohomologyIso :
    D.cohomology q ≅ classicalCoefficientCohomology S D het q hiso :=
  NatIso.ofComponents (fun i => by
    letI := hiso i
    exact asIso (comparison(i, q))) (fun a =>
      classicalCoefficientCohomologyMap_comm S D q a (het a))

end Langlands.Cohomology.ArtinComparison
