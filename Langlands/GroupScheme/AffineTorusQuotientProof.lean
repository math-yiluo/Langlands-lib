import Langlands.GroupScheme.AffineTorusQuotient
import Langlands.GroupScheme.AffinePointComparison
import Langlands.GroupScheme.Rational.FppfQuotientSmooth

/-! # Descent of a smooth quotient from affine tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

universe u

namespace AffineTorusQuotient

open AffinePointComparison SemiCartesianMonoidalCategory Limits

variable {R : CommRingCat.{u}} {H G C T : GroupScheme (Spec R)}

private theorem exact_all [IsAffine H.X.left] [IsAffine G.X.left] [IsSeparated C.X.hom]
    (j : H ⟶ G) (q : G ⟶ C)
    (hi : ∀ A (x y : H.affinePoints A), x ≫ j.hom.hom = y ≫ j.hom.hom → x = y)
    (he : ∀ A (b : G.affinePoints A), b ≫ q.hom.hom = 1 ↔
      ∃ a : H.affinePoints A, a ≫ j.hom.hom = b) :
    Mono j.hom.hom ∧ ∀ (U : Over (Spec R)) (g : U ⟶ G.X),
      g ≫ q.hom.hom = 1 ↔ g ∈ (SubgroupFunctor.range j).carrier U := by
  have hj : j.hom.hom ≫ q.hom.hom = 1 := by
    apply (cancel_epi (presentation H).hom).mp
    rw [← Category.assoc, MonObj.comp_one]
    exact (he _ _).2 ⟨_, rfl⟩
  have : IsAffine (kernel q).X.left := isAffine_of_isAffineHom (kernelι q).hom.hom.left
  let e := presentation (kernel q)
  obtain ⟨a, ha⟩ := (he _ (e.hom ≫ (kernelι q).hom.hom)).1
    ((kernelPointsEquiv q _ e.hom).property)
  let l := e.inv ≫ a
  have hl : l ≫ j.hom.hom = (kernelι q).hom.hom := by
    rw [show l = e.inv ≫ a from rfl, Category.assoc, ha, e.inv_hom_id_assoc]
  let k := (kernelPointsEquiv q H.X).symm ⟨j.hom.hom, hj⟩
  have hk : k ≫ (kernelι q).hom.hom = j.hom.hom :=
    congrArg Subtype.val ((kernelPointsEquiv q H.X).apply_symm_apply ⟨j.hom.hom, hj⟩)
  have hkl : k ≫ l = 𝟙 _ := by
    apply (cancel_epi (presentation H).hom).mp
    apply hi
    rw [Category.comp_id, Category.assoc, Category.assoc, hl, hk]
  constructor
  · constructor
    intro U x y h
    have hxy : x ≫ k = y ≫ k := by
      apply (cancel_mono (kernelι q).hom.hom).mp
      rw [Category.assoc, Category.assoc, hk, h]
    simpa only [Category.assoc, hkl, Category.comp_id] using congrArg (· ≫ l) hxy
  · intro U g
    rw [SubgroupFunctor.mem_range]
    constructor
    · intro h
      refine ⟨(kernelPointsEquiv q U).symm ⟨g, h⟩ ≫ l, ?_⟩
      rw [Category.assoc, hl]
      exact congrArg Subtype.val ((kernelPointsEquiv q U).apply_symm_apply ⟨g, h⟩)
    · rintro ⟨a', rfl⟩
      rw [Category.assoc, hj, MonObj.comp_one]

private theorem smooth_surj [Smooth H.X.hom] (j : H ⟶ G) [Mono j.hom.hom]
    (q : G ⟶ C) (t : T ⟶ G)
    (he : ∀ (U : Over (Spec R)) (g : U ⟶ G.X),
      g ≫ q.hom.hom = 1 ↔ g ∈ (SubgroupFunctor.range j).carrier U)
    (hf : Flat (t ≫ q).hom.hom.left) (hs : Surjective (t ≫ q).hom.hom.left)
    (hc : QuasiCompact (t ≫ q).hom.hom.left) :
    Smooth q.hom.hom.left ∧ Surjective q.hom.hom.left := by
  have hpb := (QuotientCell.multiplication_isPullback j t.hom.hom q.hom.hom (by
    intro U g h
    rw [← he, MonObj.mul_comp, GrpObj.inv_comp]
    exact inv_mul_eq_one.symm)).map (Over.forget (Spec R))
  change IsPullback (QuotientCell.multiplication j t.hom.hom).left
    (fst T.X H.X).left q.hom.hom.left (t.hom.hom ≫ q.hom.hom).left at hpb
  have hsource : Smooth (fst T.X H.X).left := by
    change Smooth (pullback.fst T.X.hom H.X.hom)
    infer_instance
  have : Surjective (t.hom.hom.left ≫ q.hom.hom.left) := hs
  exact ⟨MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    hpb.flip ⟨⟨hs, hf⟩, hc⟩ hsource, Surjective.of_comp t.hom.hom.left q.hom.hom.left⟩

private def diagApp (R : CommRingCat.{u}) (X : Type u) [AddCommGroup X]
    (A : CommAlgCat.{u} R) :
    (affinePointFunctor (Diagonalizable.groupScheme R X).toGrp).obj A ≅
      (Diagonalizable.functor R X).obj A :=
  (Corepresented.affinePointsEquiv _ (Diagonalizable.grpCorepresentation R X) A).toGrpIso

private def diagIso (R : CommRingCat.{u}) (X : Type u) [AddCommGroup X] :
    affinePointFunctor (Diagonalizable.groupScheme R X).toGrp ≅ Diagonalizable.functor R X :=
  NatIso.ofComponents (diagApp R X)
    (fun f => GrpCat.ext fun x =>
      Corepresented.affinePointsEquiv_naturality _ (Diagonalizable.grpCorepresentation R X) f x)

private theorem diag_affine (R : CommRingCat.{u}) (X : Type u) [AddCommGroup X] :
    IsAffine (Diagonalizable.groupScheme R X).toGrp.X.left := by
  change IsAffine (Spec _)
  infer_instance

end AffineTorusQuotient

open AffineTorusQuotient AffinePointComparison

set_option maxHeartbeats 900000 in
theorem affineTorusQuotient : AffineTorusQuotientStatement.{u} := by
  intro R _ Q X _ _ r hr H G _ _ _ i p s hi he hsp
  have := diag_affine R Q
  have := diag_affine R X
  have := isAffineHom_of_isAffine (Diagonalizable.groupScheme R Q).toGrp.X.hom
  let j := AffinePointComparison.map i
  let q := AffinePointComparison.map (p ≫ (diagIso R Q).inv)
  let t := AffinePointComparison.map ((diagIso R X).hom ≫ s)
  have hj (A) (a : H.affinePoints A) : a ≫ j.hom.hom = i.app A a :=
    map_points i A a
  have hq (A) (b : G.affinePoints A) :
      (diagIso R Q).hom.app A (b ≫ q.hom.hom) = p.app A b := by
    unfold q
    rw [map_points]
    exact ConcreteCategory.congr_hom ((diagIso R Q).inv_hom_id_app A) (p.app A b)
  have ht (A) (x : affinePoints (Diagonalizable.groupScheme R X).toGrp A) :
      x ≫ t.hom.hom = s.app A ((diagIso R X).hom.app A x) :=
    map_points ((diagIso R X).hom ≫ s) A x
  have hinj (A) := (ConcreteCategory.bijective_of_isIso ((diagIso R Q).hom.app A)).1
  obtain ⟨hj', hall⟩ := exact_all j q (by
    intro A x y h
    exact hi A ((hj A x).symm.trans (h.trans (hj A y)))) (by
    intro A b
    refine ((hinj A).eq_iff (a := b ≫ q.hom.hom) (b := 1)).symm.trans ?_
    rw [hq, map_one]
    refine (he A b).trans ?_
    exact exists_congr fun a => (congrArg (· = b) (hj A a)).symm.to_iff)
  have htq : t ≫ q = Diagonalizable.restrictMap R r := by
    apply AffinePointComparison.hom_ext
    intro A x
    apply hinj A
    change (diagIso R Q).hom.app A (x ≫ t.hom.hom ≫ q.hom.hom) = _
    rw [← Category.assoc, hq, ht]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hsp A)
      ((diagIso R X).hom.app A x)).trans ?_
    exact (Corepresented.groupSchemeMap_affinePoints (Diagonalizable.grpCorepresentation R X)
      (Diagonalizable.grpCorepresentation R Q) (Diagonalizable.restrict R r) x).symm
  obtain ⟨hf, hs⟩ := Diagonalizable.flat_and_surjective_restrictMap R r hr
  have hc := isAffineHom_of_isAffine (Diagonalizable.restrictMap R r).hom.hom.left
  obtain ⟨hsm, hsurj⟩ := smooth_surj j q t hall (by rw [htq]; exact hf)
    (by rw [htq]; exact hs) (by rw [htq]; infer_instance)
  exact ⟨j, q, t, hj', hsm, hsurj, hall, htq, hj, hq, ht⟩

end Langlands.GroupScheme
