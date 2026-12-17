import Langlands.Ngo.Counting.DegreeTwists
import Langlands.Ngo.Counting.FreeQuotientProof
import Langlands.Ngo.Counting.LatticeGroupExistence.Cycles
import Langlands.GroupScheme.AffineStabilizersProof
import Langlands.GroupScheme.Lie.RelativeVectorBaseChangeProof

/-! # Geometric twists and the degree of a finite extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology

universe u

namespace DegreeComparison

section Points

variable {S T : Scheme.{u}} (b : T ⟶ S) {U : Over S} {V : Over T}
  (j : U ≅ (Over.map b).obj V)

/-- Project a point along the pullback and change the test scheme by `j`. -/
private def points (X : Over S) : (V ⟶ (Over.pullback b).obj X) ≃ (U ⟶ X) :=
  ((Over.mapPullbackAdj b).homEquiv V X).symm.trans
    { toFun := fun x => j.hom ≫ x
      invFun := fun x => j.inv ≫ x
      left_inv := fun x => j.inv_hom_id_assoc x
      right_inv := fun x => j.hom_inv_id_assoc x }

private def groupPoints (G : GroupScheme S) :
    (V ⟶ ((GroupScheme.baseChange b).obj G).X) ≃* (U ⟶ G.X) where
  __ := points b j G.X
  map_mul' p q := by
    change j.hom ≫ baseChangePointsEquiv b G V (p * q) =
      (j.hom ≫ baseChangePointsEquiv b G V p) * (j.hom ≫ baseChangePointsEquiv b G V q)
    rw [map_mul, MonObj.comp_mul]

private lemma act {G : GroupScheme S} {X : Over S} (a : SchemeAction G X)
    (p : V ⟶ ((GroupScheme.baseChange b).obj G).X) (x : V ⟶ (Over.pullback b).obj X) :
    points b j X ((Lie.pullAction b a).act p x) =
      a.act (groupPoints b j G p) (points b j X x) := by
  change j.hom ≫ ((Over.mapPullbackAdj b).homEquiv V X).symm _ = _
  rw [Lie.pullAction_apply, a.naturality]
  rfl

/-- Change the test scheme in a quasi-compact fibre by an isomorphism. -/
private lemma fibre {A B C D : Scheme.{u}} (p : A ⟶ B) (x : C ⟶ B) (j : D ≅ C)
    (h : QuasiCompact (pullback.snd p (j.hom ≫ x))) : QuasiCompact (pullback.snd p x) := by
  let i := pullback.map p x p (j.hom ≫ x) (𝟙 _) j.inv (𝟙 _) (by simp) (by simp)
  have hi : i ≫ pullback.snd _ _ ≫ j.hom = pullback.snd p x := by
    simp [i]
  rw [← hi]
  have : IsIso i := by
    unfold i
    infer_instance
  infer_instance

end Points

open LatticeQuotient

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
  (s : AlgebraicClosure E ≃ₐ[k] AlgebraicClosure k)

private def testIso : Test k ≅ (Over.map (Spec.algebraMap k E)).obj (Test E) :=
  Over.isoMk (Scheme.Spec.mapIso s.toRingEquiv.toCommRingCatIso.op) (by
    change Spec.map (CommRingCat.ofHom s.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k E)) = Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext t
    exact s.commutes t)

variable [Finite k] [Finite E]

set_option backward.isDefEq.respectTransparency false in
private lemma frobenius {X : Over (Spec (.of k))}
    (x : Test E ⟶ (Over.pullback (Spec.algebraMap k E)).obj X) :
    points _ (testIso s) X (frobTest E ≫ x) =
      (fun y : Test k ⟶ X => frobTest k ≫ y)^[Module.finrank k E]
        (points _ (testIso s) X x) := by
  rw [frob_iter]
  apply Over.OverMorphism.ext
  let j := Spec.map (CommRingCat.ofHom s.toRingHom)
  let π := pullback.fst X.hom (Spec.algebraMap k E)
  change j ≫ ((frobTest E).left ≫ x.left) ≫ π =
    (ringTestMap k _).left ≫ j ≫ x.left ≫ π
  rw [Category.assoc, ← Category.assoc j, ← Category.assoc _ j]
  apply congrArg (fun f : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of (AlgebraicClosure E)) =>
    f ≫ x.left ≫ π)
  unfold j frobTest
  rw [ringTestMap_left, ringTestMap_left, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of (AlgebraicClosure E) ⟶
      CommRingCat.of (AlgebraicClosure k) => Spec.map f)
  ext z
  change s (Frob E z) = (Frob k ^ Module.finrank k E) (s z)
  apply s.symm.injective
  rw [AlgEquiv.symm_apply_apply, Frob, FiniteField.geometricFrobenius_eq_iff,
    ← map_pow, Module.natCard_eq_pow_finrank (K := k), frob_pow, AlgEquiv.symm_apply_apply]

end DegreeComparison

open DegreeComparison

/-- Scalar extension of the action realizes the degree power on twisted points
and on changes of trivialization. -/
theorem degreeTwists : DegreeTwistsStatement.{u} := by
  intro k _ _ G _ X _ a E _ _ _ b GE XE n σ τ
  let s := IsAlgClosure.equiv k (AlgebraicClosure E) (AlgebraicClosure k)
  let j := testIso s
  let aE : SchemeAction GE.toGrp XE := Lie.pullAction b a
  let f : geometricPoints E GE ≃* geometricPoints k G := groupPoints b j G.toGrp
  let r : RingPoint E XE (AlgebraicClosure E) ≃ RingPoint k X (AlgebraicClosure k) :=
    points b j X
  let _ := geometricAction k G a
  let _ := geometricAction E GE aE
  have ha (p : geometricPoints E GE) (x : RingPoint E XE (AlgebraicClosure E)) :
      r (p • x) = f p • r x := act b j a p x
  have hf (p : geometricPoints E GE) :
      f (geometricFrobeniusOnPoints E GE.toGrp p) = (σ ^ n) (f p) := by
    change _ = (MulAut.toPerm (geometricPoints k G) (σ ^ n)) (f p)
    rw [map_pow]
    exact frobenius (X := G.X) s p
  have hr (x : RingPoint E XE (AlgebraicClosure E)) :
      r (pointFrobenius E XE x) = (τ ^ n) (r x) := frobenius (X := X) s x
  refine ⟨s.toRingEquiv, aE, f, r, fun t => s.commutes t, rfl,
    fun _ => rfl, fun _ => rfl, ha, hf, hr, ?_, ?_⟩
  · intro h x
    obtain ⟨i, hi⟩ := ActionStabilizer.pullback_fibre a b _ x.left
    have : QuasiCompact (pullback.snd (ActionStabilizer.stabProj a).left
        (x.left ≫ pullback.fst X.hom b)) :=
      fibre _ _ ((Over.forget _).mapIso j) (h (r x))
    exact (congrArg (fun f => QuasiCompact f) hi).mp (by infer_instance)
  · obtain ⟨e, ho, hm, _⟩ := freeQuotient.{u, u, u, u, 0} _ _ _ _
      (geometricAction_frobenius E GE aE) _ _ _ _ (degreeAction k G a n)
      f.toMonoidHom r f.surjective r.surjective hf hr ha (by
        intro x y hxy
        obtain rfl := r.injective hxy
        refine ⟨1, ⟨map_one f, one_smul _ _⟩, fun p hp => f.injective ?_⟩
        exact hp.1.trans (map_one f).symm)
    exact ⟨e, ho, hm⟩

end Langlands.Ngo.Counting
