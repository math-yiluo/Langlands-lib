import Langlands.GroupScheme.Reductive.CentralTorusSurjectivityProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.AbelianScheme.AlgClosedIsogenyPointLifting
import Langlands.GroupScheme.SimplyConnected.DerivedCover

/-! # Geometric points of a connected reductive group as central times derived-cover points -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

variable {k : Type u} [Field k]

/-- A point with values in an algebraically closed field lifts along a surjective morphism of
schemes over `k` that is locally of finite type. -/
theorem exists_affinePoint_lift_of_surjective {X Y : Over (Spec (CommRingCat.of k))}
    (f : X ⟶ Y) [LocallyOfFiniteType f.left] [Surjective f.left]
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (v : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Y) :
    ∃ x : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ X, x ≫ f = v := by
  obtain ⟨x, hx⟩ :=
    Langlands.exists_point_lift_of_locallyOfFiniteType_surjective (K := K) f.left v.left
  refine ⟨Over.homMk x ?_, Over.OverMorphism.ext hx⟩
  rw [← Over.w f, ← Category.assoc, hx, Over.w v]

/-- **Central decomposition of geometric points.** Let `π ≫ d : C ⟶ H` be the simply connected
cover of the derived subgroup of a connected reductive group `H` over `k`, and `K` an
algebraically closed extension of `k`. Every point `x ∈ H(K)` is a product `z (π ≫ d)(c)` of a
point `z` commuting with all of `H(K)` and lying in the image of every maximal torus of `H`, and
the image of a point `c ∈ C(K)`. -/
theorem exists_central_mul_coverPoint {H D C : GroupScheme (Spec (CommRingCat.of k))}
    {d : D ⟶ H} {π : C ⟶ D} (hc : IsSimplyConnectedDerivedCover d π)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (x : H.affinePoints (CommAlgCat.of k K)) :
    ∃ (z : H.affinePoints (CommAlgCat.of k K)) (c : C.affinePoints (CommAlgCat.of k K)),
      x = z * C.affinePointsTarget (π ≫ d) (CommAlgCat.of k K) c ∧
      (∀ y : H.affinePoints (CommAlgCat.of k K), z * y = y * z) ∧
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of k))) (t : T.toGrp ⟶ H), IsMaximalTorus t →
        z ∈ (affinePointsTarget T.toGrp t (CommAlgCat.of k K)).range := by
  obtain ⟨Z, i, hZaff, hZft, -, -, hicent, hsurj⟩ :=
    reductiveCentralTorusSurjectivity k H D d hc.isConnectedReductive hc.isDerivedSubgroup
  have : Surjective (subgroupProductMap i d).left := ⟨hsurj⟩
  have : LocallyOfFiniteType (subgroupProductMap i d).left := by
    have : Smooth D.X.hom :=
      hc.isSimplyConnectedCover.isSemisimple.isConnectedReductive.smooth
    have : LocallyOfFiniteType Z.toGrp.X.hom := hZft
    have : LocallyOfFiniteType ((subgroupProductMap i d).left ≫ H.X.hom) := by
      rw [Over.w, Over.tensorObj_hom]
      infer_instance
    exact locallyOfFiniteType_of_comp _ H.X.hom
  obtain ⟨w, hw⟩ := exists_affinePoint_lift_of_surjective (subgroupProductMap i d) K x
  have hπ := hc.isSimplyConnectedCover.isCentralIsogeny
  have := hπ.surjective
  have := hπ.locallyOfFinitePresentation
  obtain ⟨v, hv⟩ := exists_affinePoint_lift_of_surjective π.hom.hom K
    (w ≫ CartesianMonoidalCategory.snd _ _)
  refine ⟨(w ≫ CartesianMonoidalCategory.fst _ _) ≫ i.hom.hom, v, ?_, ?_, ?_⟩
  · change x = (w ≫ CartesianMonoidalCategory.fst _ _) ≫ i.hom.hom * v ≫ (π ≫ d).hom.hom
    rw [← hw, subgroupProductMap, MonObj.comp_mul, Grp.comp_hom_hom, ← Category.assoc v, hv,
      Category.assoc, Category.assoc]
  · intro y
    exact (hicent _ (w ≫ CartesianMonoidalCategory.fst _ _) _ (𝟙 _) y).eq.trans rfl
  · intro T t ht
    have hz := center_le_torusCentralizer t _
      (hicent _ (w ≫ CartesianMonoidalCategory.fst _ _))
    rw [maximalTorusCentralizer k H hc.isConnectedReductive T t ht] at hz
    obtain ⟨τ, hτ⟩ := SubgroupFunctor.mem_range.1 hz
    exact ⟨τ, hτ⟩

end Langlands.Endoscopy.Weighted
