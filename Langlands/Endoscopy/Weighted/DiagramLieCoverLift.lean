import Langlands.GroupScheme.AffinePoints
import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.Reductive.CentralTorusSurjectivityProof
import Langlands.GroupScheme.SchemeActionRationalOrbit

/-! # Geometric points of a reductive group modulo its centre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
  {G D A : GroupScheme (Spec (CommRingCat.of F))}

private theorem lift_geometric_point {X Y : Over (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType X.hom] (f : X ⟶ Y) (hf : Function.Surjective f.left)
    (y : (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of F) K)) ⟶ Y) :
    ∃ x, x ≫ f = y := by
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left Y.hom
  obtain ⟨x, hx⟩ := exists_rationalPoint_lift_of_mem_range f.left y.left
    (hf (y.left (IsLocalRing.closedPoint K)))
  have hX : x ≫ X.hom = ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of (CommRingCat.of F) K))).hom := by
    rw [← Over.w f, ← Category.assoc, hx]
    exact Over.w y
  exact ⟨Over.homMk x hX, Over.OverMorphism.ext hx⟩

/-- Over an algebraically closed extension the image of the simply connected
cover of the derived group meets every coset of the centre. -/
theorem IsSimplyConnectedDerivedCover.exists_central_mul_lift {i : D ⟶ G} {p : A ⟶ D}
    (h : IsSimplyConnectedDerivedCover i p) (g : Lie.AffinePoints G K) :
    ∃ a : Lie.AffinePoints A K, ∃ c : Lie.AffinePoints G K,
      c ∈ (center G).carrier _ ∧ g = c * (a ≫ (p ≫ i).hom.hom) := by
  obtain ⟨Z, z, -, hZ, -, -, hc, hsurj⟩ :=
    reductiveCentralTorusSurjectivity F G D i h.isConnectedReductive h.isDerivedSubgroup
  have : Smooth D.X.hom := h.isSimplyConnectedCover.isSemisimple.isConnectedReductive.smooth
  have : Smooth A.X.hom :=
    h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  have : LocallyOfFiniteType (Z.toGrp.X ⊗ D.X).hom := by
    change LocallyOfFiniteType (pullback.fst Z.toGrp.X.hom D.X.hom ≫ Z.toGrp.X.hom)
    infer_instance
  obtain ⟨w, hw⟩ := lift_geometric_point (K := K) (subgroupProductMap z i) hsurj g
  obtain ⟨a, ha⟩ := lift_geometric_point (K := K) p.hom.hom
    h.isSimplyConnectedCover.isCentralIsogeny.surjective.1 (w ≫ snd Z.toGrp.X D.X)
  refine ⟨a, _, hc _ (w ≫ fst Z.toGrp.X D.X), ?_⟩
  rw [← hw, subgroupProductMap, MonObj.comp_mul, Grp.comp_hom_hom, ← Category.assoc a, ha,
    Category.assoc, Category.assoc]

end Langlands.GroupScheme
