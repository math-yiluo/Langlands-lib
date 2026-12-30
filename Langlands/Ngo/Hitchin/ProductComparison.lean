import Langlands.Ngo.Hitchin.ProperFamily
import Langlands.Ngo.Hitchin.HiggsFiberPoint

/-! # Comparisons with the diagonal groupoid on geometric points -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.Stacks.PointGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct.ProductPresentation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {k : Type u} [Field k]
  {S T : Type (u+1)} [Category.{u} S] [Category.{u} T] {p : S ⥤ T}
  (b : ProductPresentation p)

local notation "s₀" => Spec (CommRingCat.of k)
local notation "t₀" => Over.mk (𝟙 s₀)

/-- Values of the quotient map on the original factors and its arrows over the base field. -/
structure QuotientPoints (F : LocallyDiscrete (Over s₀)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1}) where
  obj : S → Obj F t₀
  arrows : ∀ x y, b.arrows.Arrow x y ≃ (obj x ⟶ obj y)
  cover : ∀ M, ∃ x, Nonempty (obj x ≅ M)

variable {b} {F : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ Cat.{u+1,u+1}}
  (Q : b.QuotientPoints F)

namespace QuotientPoints

/-- A family on a proper scheme containing representatives up to diagonal translation. -/
structure Representatives where
  scheme : Over s₀
  proper : IsProper scheme.hom
  family : Obj F scheme
  meets : ∀ x : S, ∃ (y : S) (a : t₀ ⟶ scheme),
    Nonempty (b.arrows.Arrow y x) ∧ Nonempty (pull a family ≅ Q.obj y)

/-- Having one representative per orbit suffices. -/
def properFamily [IsGroupoid (Obj F t₀)] (R : Q.Representatives) : ProperFamily F where
  scheme := R.scheme
  proper := R.proper
  obj := R.family
  covers M := by
    obtain ⟨x, ⟨e⟩⟩ := Q.cover M
    obtain ⟨y, a, ⟨d⟩, ⟨i⟩⟩ := R.meets x
    exact ⟨a, ⟨i ≪≫ asIso (Q.arrows y x d) ≪≫ e⟩⟩

variable {D : Type (u+1)} [Category.{u+1} D] (e : T ≌ D)
  (g : Obj F (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ⥤ D)

/-- A comparison with gluing, including the effect on each diagonal arrow. -/
structure Gluing where
  identify : ∀ x, g.obj (Q.obj x) ≅ e.functor.obj (p.obj x)
  map_arrow : ∀ x y (d : b.arrows.Arrow x y),
    g.map (Q.arrows x y d) ≫ (identify y).hom =
      (identify x).hom ≫ e.functor.map (b.arrows.realize x y d)

variable {Q e g} (c : Q.Gluing e g)

include c in
/-- On represented objects the arrow map of `g` is determined by diagonal arrows. -/
theorem map_bijective (x y : S) :
    Function.Bijective (fun f : Q.obj x ⟶ Q.obj y => g.map f) := by
  let m := (Q.arrows x y).symm.trans ((b.arrows.realize x y).trans
    (e.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (c.identify x).symm (c.identify y).symm)))
  suffices (fun f : Q.obj x ⟶ Q.obj y => g.map f) = m by rw [this]; exact m.bijective
  funext f
  obtain ⟨d, rfl⟩ := (Q.arrows x y).surjective f
  simp only [m, Equiv.trans_apply, Equiv.symm_apply_apply]
  change g.map _ = (c.identify x).hom ≫ e.functor.map (b.arrows.realize x y d) ≫
    (c.identify y).inv
  rw [← Category.assoc, ← c.map_arrow, Category.assoc, Iso.hom_inv_id, Category.comp_id]

include c in
/-- The comparison is an equivalence on the base field. -/
theorem isEquivalence : g.IsEquivalence := by
  let j := inducedFunctor Q.obj
  have : j.IsEquivalence :=
    ⟨(fullyFaithfulInducedFunctor Q.obj).faithful,
      (fullyFaithfulInducedFunctor Q.obj).full, ⟨Q.cover⟩⟩
  have : (j ⋙ g).IsEquivalence := by
    refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
    · intro x y f f' h
      exact InducedCategory.hom_ext ((map_bijective c x y).injective h)
    · intro x y t
      obtain ⟨f, hf⟩ := (map_bijective c x y).surjective t
      exact ⟨InducedCategory.homMk f, hf⟩
    · intro N
      let := b.cover
      let x := p.objPreimage (e.inverse.obj N)
      exact ⟨x, ⟨c.identify x ≪≫ e.functor.mapIso (p.objObjPreimageIso (e.inverse.obj N)) ≪≫
        e.counitIso.app N⟩⟩
  exact Functor.isEquivalence_of_comp_left j g

/-- Compatibility on the identity test of a morphism of stacks. -/
abbrev AtField {M : LocallyDiscrete (Over s₀)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1}} (Q : b.QuotientPoints F)
    (ζ : Pseudofunctor.StrongTrans F M) (e : T ≌ M.obj (.mk (op t₀))) :=
  Q.Gluing e (ζ.app (.mk (op t₀))).toFunctor

end QuotientPoints

section Fiber
variable [IsAlgClosed k] {B : Scheme.{u}} (X : Over B) {C : Over X.left}
  {f : Spec (CommRingCat.of k) ⟶ B} (a : Parameter X C (Over.mk f))
  {G : GroupScheme X.left} {V : Over X.left} [ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ)
  {p' : S ⥤ HiggsFiber X a χ h} {b' : ProductPresentation p'}
  (Q' : b'.QuotientPoints F)
  (ζ : Pseudofunctor.StrongTrans F (higgsFiberStack X a χ h))

set_option maxHeartbeats 1850000 in
/-- The geometric-point comparison and proper representatives give the topological
product formula under the indicated stack geometry hypotheses. -/
theorem product_homeomorphism (R : Q'.Representatives)
    (c : Q'.AtField (M := higgsFiberStack X a χ h) ζ (higgsFiberAtParameter X a χ h))
    (hd : IsDeligneMumford F) (hs : IsSeparatedStack F) (ht : LocallyOfFiniteTypeStack F)
    (md : IsDeligneMumford (higgsFiberStack X a χ h))
    (ms : IsSeparatedStack (higgsFiberStack X a χ h))
    (mt : LocallyOfFiniteTypeStack (higgsFiberStack X a χ h)) :
    IsProperStack F ∧ IsHomeomorph (pointsMap ζ) ∧ IsProperStack (higgsFiberStack X a χ h) := by
  let := hd.groupoids
  have hp := (Q'.properFamily R).isProperStack hd.isArtinStack hs ht
  exact ⟨hp, properDMHomeomorphismStatement k F _ ζ hd hp md ms mt
    (QuotientPoints.isEquivalence c)⟩

end Fiber
end Langlands.Ngo.Hitchin.DiscProduct.ProductPresentation
