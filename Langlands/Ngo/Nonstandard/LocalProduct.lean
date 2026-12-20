import Langlands.Ngo.Nonstandard.TorsorCount

/-! # Cancellation in a stable product of local scheme counts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting GroupScheme GaloisPoint AlgebraicGeometry.PointTopology

universe u v w

/-- A distinguished local action over an extension, with its identification
with the scalar extension of the original action. -/
structure LocalModel (k : Type u) [Field k] (G : CommGroupScheme (Spec (.of k)))
    {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X)
    (E : Type u) [Field E] [Algebra k E] where
  group : CommGroupScheme (Spec (.of E))
  space : Over (Spec (.of E))
  action : SchemeAction group.toGrp space
  groupIso : (GroupScheme.baseChange (Spec.algebraMap k E)).obj G.toGrp ≅ group.toGrp
  spaceIso : (Over.pullback (Spec.algebraMap k E)).obj X ≅ space
  equivariant : IsActionMap (Lie.pullAction (Spec.algebraMap k E) a) action groupIso.hom spaceIso.hom

/-- A simply transitive auxiliary factor over the residue field of a place. -/
structure AuxiliaryPlace (E : Type u) [Field E] where
  residue : Type u
  [field : Field residue]
  [finite : Finite residue]
  [algebra : Algebra E residue]
  group : CommGroupScheme (Spec (.of residue))
  space : Over (Spec (.of residue))
  action : SchemeAction group.toGrp space
  torsor : IsGeometricTorsor residue group action

namespace AuxiliaryPlace
attribute [local instance] field finite algebra
variable {E : Type u} [Field E] (V : AuxiliaryPlace E)

theorem finite_twists : GroupoidCardinality.IsFinite (SchemeTwists V.residue V.group V.action) := by
  let := geometricAction V.residue V.group V.action
  exact (stableCard_of_torsor _ _ (geometricAction_frobenius V.residue V.group V.action)
    V.torsor.1 V.torsor.2).choose

/-- Unweighted groupoid count over the residue field. -/
def count : ℂ := stableCard V.finite_twists

theorem count_eq_one : V.count = 1 := by
  let := geometricAction V.residue V.group V.action
  exact (stableCard_of_torsor _ _ (geometricAction_frobenius V.residue V.group V.action)
    V.torsor.1 V.torsor.2).choose_spec

end AuxiliaryPlace

variable {k : Type u} [Field k] [Finite k] {G H : CommGroupScheme (Spec (.of k))}
  {X Y : Over (Spec (.of k))} {a : SchemeAction G.toGrp X} {b : SchemeAction H.toGrp Y}
  {E : Type u} [Field E] [Algebra k E] [Finite E]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType X.hom]

namespace LocalModel
variable (L : LocalModel k G a E)
  (hf : GroupoidCardinality.IsFinite (DegreeTwists k G a (Module.finrank k E)))

include hf in
theorem finite_twists : GroupoidCardinality.IsFinite (SchemeTwists E L.group L.action) :=
  (hf.of_equivalence (extensionTwistsEquiv k G a E)).of_equivalence
    (schemeTwistsOfIso E ((CommGroupScheme.baseChange (Spec.algebraMap k E)).obj G)
      (Lie.pullAction (Spec.algebraMap k E) a) L.group L.action L.groupIso L.spaceIso L.equivariant).symm

/-- Stable product with the distinguished neutral order, auxiliary local counts
and a further neutral order over the extension. -/
def product (A : CommGroupScheme (Spec (.of E))) [LocallyOfFiniteType A.X.hom]
    {I : Type v} [Fintype I] (V : I → AuxiliaryPlace E) : ℂ :=
  (neutralOrder E A E : ℂ) * ((neutralOrder k G E : ℂ) * stableCard (L.finite_twists hf)) *
    ∏ i, (V i).count

theorem product_eq (A : CommGroupScheme (Spec (.of E))) [LocallyOfFiniteType A.X.hom]
    {I : Type v} [Fintype I] (V : I → AuxiliaryPlace E) :
    L.product hf A V = (neutralOrder E A E : ℂ) *
      degreeMass k G a (1 : geometricPoints k G →* ℂˣ) (fun _ => rfl) (Module.finrank k E) hf := by
  rw [product, stableDegreeMass_eq_of_iso k G a E L.group L.action L.groupIso L.spaceIso
    L.equivariant hf (L.finite_twists hf)]
  simp only [AuxiliaryPlace.count_eq_one, Finset.prod_const_one, mul_one]

variable [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType Y.hom]
  (R : LocalModel k H b E)
  (hg : GroupoidCardinality.IsFinite (DegreeTwists k H b (Module.finrank k E)))

/-- Cancel the isogenous neutral groups and all auxiliary torsors. The two
neutral orders at the distinguished place stay inside the degree masses. -/
theorem degreeMass_eq_of_product
    (A B : CommGroupScheme (Spec (.of E))) [LocallyOfFiniteType A.X.hom] [LocallyOfFiniteType B.X.hom]
    (q : finiteTypeIdentityComponent A.toGrp ⟶ finiteTypeIdentityComponent B.toGrp)
    [IsFinite q.hom.hom.left] [Surjective q.hom.hom.left]
    {I : Type v} {I' : Type w} [Fintype I] [Fintype I']
    (V : I → AuxiliaryPlace E) (W : I' → AuxiliaryPlace E)
    (h : L.product hf A V = R.product hg B W) :
    degreeMass k G a (1 : geometricPoints k G →* ℂˣ) (fun _ => rfl) (Module.finrank k E) hf =
      degreeMass k H b (1 : geometricPoints k H →* ℂˣ) (fun _ => rfl) (Module.finrank k E) hg := by
  rw [product_eq, product_eq, neutralOrder_eq_of_isogeny E A B q E] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (neutralOrder_pos E B E).ne') h

end LocalModel
end Langlands.Ngo.Nonstandard
