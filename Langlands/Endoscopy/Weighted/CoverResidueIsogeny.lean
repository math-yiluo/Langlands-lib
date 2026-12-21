import Langlands.Endoscopy.Weighted.CentralProjection.ResidueCount
import Langlands.GroupScheme.Reductive.MultiplicationBaseChange
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Fibres of multiplication and the geometric residue isogeny -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RationalLie.CoverProduct

open GroupScheme CentralProjection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Multiplication

variable {S : Scheme.{u}} {Z H G : GroupScheme S}
    (z : Z ⟶ G) (i : H ⟶ G) (hz : IsCentral z)

include hz in
/-- Base change of the product isogeny in the two separate coordinates. -/
theorem baseChange_isogeny {S' : Scheme.{u}} (b : S' ⟶ S)
    (hp : IsIsogeny (prodHom z i (hz.commute_values _))) :
    IsIsogeny (prodHom ((baseChange b).map z) ((baseChange b).map i)
      ((hz.baseChange b).commute_values _)) := by
  have h := (isCentralIsogeny_of_isIso (baseChangeTensorIso b Z H).inv).isIsogeny.comp
    (hp.baseChange b)
  rwa [baseChange_prodHom b z i _ ((hz.baseChange b).commute_values _), Iso.inv_hom_id_assoc] at h

include hz in
/-- The product on pairs of points of any fixed test scheme. -/
def multiply (T : Over S) : (T ⟶ Z.X) × (T ⟶ H.X) →* (T ⟶ G.X) where
  toFun p := (p.1 ≫ z.hom.hom) * (p.2 ≫ i.hom.hom)
  map_one' := by rw [Prod.fst_one, Prod.snd_one, MonObj.one_comp, MonObj.one_comp, mul_one]
  map_mul' p q := by
    rw [Prod.fst_mul, Prod.snd_mul, MonObj.mul_comp, MonObj.mul_comp]
    exact (hz.commute_values i T _ _).mul_mul_mul_comm _ _

/-- Product pairs over a specified point are precisely lifts through the product morphism. -/
def pairFiber {T : Over S} (t : T ⟶ G.X) :
    {p // multiply z i hz T p = t} ≃
      {x : T ⟶ (Z ⊗ H).X // x ≫ (prodHom z i (hz.commute_values _)).hom.hom = t} :=
  (Equiv.subtypeEquiv (productPointsEquiv Z H T).toEquiv (fun x => by
    rw [comp_prodHom]; rfl)).symm

end Multiplication

/-- A lift in the slice is a section of the underlying scheme pullback. -/
def fiberSections {S : Scheme.{u}} {X Y T : Over S} (f : X ⟶ Y) (t : T ⟶ Y) :
    {x : T ⟶ X // x ≫ f = t} ≃
      {s : T.left ⟶ pullback f.left t.left // s ≫ pullback.snd _ _ = 𝟙 _} where
  toFun x := ⟨pullback.lift x.val.left (𝟙 _) (by
    rw [Category.id_comp]; exact congrArg (fun p => p.left) x.property), pullback.lift_snd ..⟩
  invFun s := by
    have hs : s.val ≫ pullback.fst f.left t.left ≫ f.left = t.left := by
      rw [pullback.condition, ← Category.assoc, s.property, Category.id_comp]
    refine ⟨Over.homMk (s.val ≫ pullback.fst f.left t.left) ?_, Over.OverMorphism.ext ?_⟩
    · rw [← f.w, Category.assoc, ← Category.assoc (pullback.fst ..),
        ← Category.assoc, hs, t.w]
    · exact (Category.assoc _ _ _).trans hs
  left_inv x := Subtype.ext (Over.OverMorphism.ext (pullback.lift_fst ..))
  right_inv s := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst ..
    · exact (pullback.lift_snd ..).trans s.property.symm

section Geometric

variable {K : Type u} [Field K] [IsAlgClosed K]

private theorem hasSection {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
    [IsFinite f] [Surjective f] : Nonempty {s // s ≫ f = 𝟙 _} := by
  obtain ⟨x, -⟩ := f.surjective (IsLocalRing.closedPoint K)
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨c, -, hc⟩ := nonempty_inter_closedPoints (Z := Set.univ) ⟨x, trivial⟩
    isOpen_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint f c hc, pointOfClosedPoint_comp f c hc⟩

variable {k : Type u} [Field k] [Fintype k] (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    {Z H G : GroupScheme (Spec (CommRingCat.of k))}
    (z : Z ⟶ G) (i : H ⟶ G) (hz : IsCentral z)

/-- Geometric residue points of the product isogeny, with the given Frobenius. -/
def residue (hp : IsIsogeny (prodHom z i (hz.commute_values _))) :
    ResidueIsogeny K G Z H where
  product := multiply z i hz _
  onto := by
    intro t
    let f := (prodHom z i (hz.commute_values _)).hom.hom
    have : IsFinite f.left := hp.1
    have : Surjective f.left := hp.2.2
    obtain ⟨s⟩ := hasSection (K := K) (pullback.snd f.left t.left)
    obtain ⟨p, h⟩ := (pairFiber z i hz t).symm ((fiberSections f t).symm s)
    exact ⟨p, h⟩
  finiteKer := by
    let f := (prodHom z i (hz.commute_values _)).hom.hom
    have : IsFinite f.left := hp.1
    let t : Lie.AffinePoints G K := 1
    have : Finite {s // s ≫ pullback.snd f.left t.left = 𝟙 _} :=
      Langlands.AlgebraicGeometry.FiniteEtale.finite_sections_of_isFinite
        (K := K) (pullback.snd f.left t.left)
    exact Finite.of_equiv _ ((fiberSections f t).symm.trans (pairFiber z i hz t).symm)
  equivariant a b := by
    simp only [residueFrob, multiply, MonoidHom.coe_mk, OneHom.coe_mk, Lie.affineMap_apply,
      MonObj.comp_mul, Category.assoc]

end Geometric
end Langlands.Endoscopy.Weighted.RationalLie.CoverProduct
