import Langlands.GroupScheme.ConnectedFamilies
import Langlands.GroupScheme.AlgebraicallyClosedComponentProof

/-! # Connected families detect surjectivity on components -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Opposite
open Langlands.GroupScheme.IdentityComponent

namespace Langlands.GroupScheme.SubgroupFunctor

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  {F : SubgroupFunctor G} {i : H ⟶ G}

/-- Lift a chain to a representative, keeping track of the component of
the initial lift throughout the chain. -/
theorem JoinedByFamilies.lift (hi : F.IsRepresentedBy i)
    (x : Lie.AffinePoints H k) {y : Lie.AffinePoints G k}
    (h : F.JoinedByFamilies (x ≫ i.hom.hom) y) :
    ∃ z : Lie.AffinePoints H k, z ≫ i.hom.hom = y ∧
      _root_.ConnectedComponents.mk (z.left (basePoint k)) =
        _root_.ConnectedComponents.mk (x.left (basePoint k)) := by
  let : Mono i.hom.hom := hi.1
  induction h with
  | refl => exact ⟨x, rfl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨z, hz, he⟩ := ih
    obtain ⟨T, hT, q, hq, a, b, ha, hb⟩ := hstep
    rw [← hi.2] at hq
    obtain ⟨w, rfl⟩ := mem_range.mp hq
    have hw : a ≫ w = z := by
      rw [← cancel_mono i.hom.hom, Category.assoc, ha, hz]
    refine ⟨b ≫ w, (Category.assoc _ _ _).trans hb, Eq.trans ?_ he⟩
    rw [← hw]
    exact congrArg w.left.continuous.connectedComponentsMap
      (Subsingleton.elim (.mk (b.left (basePoint k))) (.mk (a.left (basePoint k))))

/-- A chain from each subgroup point to an image point ensures that every
connected component of the representing scheme meets the image. -/
theorem connectedFamilies : ConnectedFamiliesStatement.{u} := by
  intro k _ _ G H Z _ F i f hi hp c
  let : Mono i.hom.hom := hi.1
  obtain ⟨s, rfl⟩ := pointComponent_surjective_of_isAlgClosed H c
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  let e : T ⟶ 𝟙_ (Over (Spec (CommRingCat.of k))) := Over.homMk T.hom
  let x : Lie.AffinePoints H k := e ≫ s
  obtain ⟨y, hy, hc⟩ := hp (x ≫ i.hom.hom) (by
    rw [← hi.2]
    exact mem_range.mpr ⟨x, rfl⟩)
  obtain ⟨z, hz⟩ := mem_range.mp hy
  obtain ⟨w, hw, he⟩ := hc.lift hi x
  have hz' : z ≫ f.hom.hom = w := by
    rw [← cancel_mono i.hom.hom, Category.assoc, hw]
    exact hz
  refine ⟨.mk (z.left (basePoint k)), ?_⟩
  change _root_.ConnectedComponents.mk ((z ≫ f.hom.hom).left (basePoint k)) = _
  rw [hz', he]
  change _root_.ConnectedComponents.mk (s.left (e.left (basePoint k))) =
    _root_.ConnectedComponents.mk (s.left (basePoint k))
  have h : e.left (basePoint k) = basePoint k :=
    @Subsingleton.elim (PrimeSpectrum k) _ _ _
  rw [h]

end Langlands.GroupScheme.SubgroupFunctor
