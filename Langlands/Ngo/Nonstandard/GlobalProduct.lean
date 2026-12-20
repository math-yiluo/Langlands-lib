import Langlands.Ngo.Nonstandard.LocalProduct
import Langlands.Ngo.Nonstandard.NeutralSequence
import Mathlib.CategoryTheory.Pi.Basic

/-! # From global twist groupoids to distinguished local counts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting GroupScheme GaloisPoint AlgebraicGeometry.PointTopology

universe u v w

/-- For a simply transitive action, twists exist and there is exactly one arrow
between each pair of objects, even in the absence of a rational base point. -/
theorem twists_of_torsor {P : Type v} [Group P] {M : Type w} [MulAction P M]
    (σ : MulAut P) (τ : M ≃ M) (he : ∀ p x, τ (p • x) = σ p • τ x)
    (hne : Nonempty M) (ht : ∀ x y : M, ∃! p : P, p • x = y) :
    Nonempty (TwistedGroupoid σ τ he) ∧
      ∀ x y : TwistedGroupoid σ τ he, ∃! _f : x ⟶ y, True := by
  constructor
  · obtain ⟨m⟩ := hne
    obtain ⟨p, hp, _⟩ := ht (τ m) m
    exact ⟨ActionCategory.objEquiv P (TwistedPoint σ τ he) ⟨m, p, hp⟩⟩
  · intro x y
    obtain ⟨g, hg, hu⟩ := ht x.back.point y.back.point
    have h : g • x.back = y.back := by
      apply TwistedPoint.ext hg
      apply (ht (τ y.back.point) y.back.point).unique
      · rw [← hg]
        exact (g • x.back).fixed
      · exact y.back.fixed
    refine ⟨⟨g, h⟩, trivial, fun f _ => Functor.Elements.hom_ext (hu f.hom ?_)⟩
    exact congrArg TwistedPoint.point (show f.hom • x.back = y.back from f.map_val)

namespace AuxiliaryPlace
attribute [local instance] field finite algebra
variable {E : Type u} [Field E] (V : AuxiliaryPlace E)

/-- Twisted points at an auxiliary place, with arrows. -/
abbrev Twists := SchemeTwists V.residue V.group V.action

theorem twists : Nonempty V.Twists ∧ ∀ x y : V.Twists, ∃! _f : x ⟶ y, True := by
  let := geometricAction V.residue V.group V.action
  exact twists_of_torsor _ _ (geometricAction_frobenius V.residue V.group V.action) V.torsor.1 V.torsor.2

/-- Forgetting all the auxiliary places is an equivalence of categories. -/
def forgetEquiv (C : Type*) [Category C] {I : Type v} (W : I → AuxiliaryPlace E) :
    (C × (∀ i, (W i).Twists)) ≌ C := by
  let F := CategoryTheory.Prod.fst C (∀ i, (W i).Twists)
  have faithful : F.Faithful := by
    constructor
    intro x y f g h
    exact Prod.ext h (funext fun i => ((W i).twists.2 (x.2 i) (y.2 i)).unique
      (show True from trivial) trivial)
  have full : F.Full := by
    constructor
    intro x y f
    exact ⟨⟨f, fun i => ((W i).twists.2 (x.2 i) (y.2 i)).choose⟩, rfl⟩
  have ess : F.EssSurj := by
    constructor
    intro x
    exact ⟨(x, fun i => Classical.choice (W i).twists.1), ⟨Iso.refl x⟩⟩
  have : F.IsEquivalence := ⟨faithful, full, ess⟩
  exact F.asEquivalence

end AuxiliaryPlace

attribute [local instance] NeutralSequence.middle_lft NeutralSequence.quotient_lft

/-- A product presentation over `E`. The distinguished action is identified
with the given action after scalar extension. The groupoid equivalence is the
geometric input to the point count. -/
structure GlobalProduct (k : Type u) [Field k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X)
    (E : Type u) [Field E] [Algebra k E] [Finite E] where
  seq : NeutralSequence k G E
  space : Over (Spec (.of E))
  action : SchemeAction seq.P.toGrp space
  distinguished : LocalModel k G a E
  places : Type u
  [finite : Fintype places]
  aux : places → AuxiliaryPlace E
  decompose : SchemeTwists E seq.P action ≌
    (SchemeTwists E distinguished.group distinguished.action × (∀ i, (aux i).Twists))

namespace GlobalProduct
attribute [local instance] finite
variable {k : Type u} [Field k] [Finite k] {G H : CommGroupScheme (Spec (.of k))}
  [LocallyOfFiniteType G.X.hom] {X Y : Over (Spec (.of k))}
  {a : SchemeAction G.toGrp X} {b : SchemeAction H.toGrp Y}
  {E : Type u} [Field E] [Algebra k E] [Finite E]
  (L : GlobalProduct k G a E)

/-- The distinguished projection of the product presentation. -/
def projection : SchemeTwists E L.seq.P L.action ≌
    SchemeTwists E L.distinguished.group L.distinguished.action :=
  L.decompose.trans (AuxiliaryPlace.forgetEquiv _ L.aux)

variable [LocallyOfFiniteType X.hom]
  (hf : GroupoidCardinality.IsFinite (DegreeTwists k G a (Module.finrank k E)))

include hf in
theorem finite_global : GroupoidCardinality.IsFinite (SchemeTwists E L.seq.P L.action) :=
  (L.distinguished.finite_twists hf).of_equivalence L.projection

/-- Global stable count with the order of the neutral group over `E`. -/
def count : ℂ := (neutralOrder E L.seq.P E : ℂ) * stableCard (L.finite_global hf)

/-- The point count formula after splitting the neutral order. -/
theorem count_eq_product : L.count hf = L.distinguished.product hf L.seq.A L.aux := by
  rw [count, L.seq.order_eq, Nat.cast_mul, stableCard_equivalence L.projection _
    (L.distinguished.finite_twists hf), LocalModel.product]
  simp only [AuxiliaryPlace.count_eq_one, Finset.prod_const_one, mul_one, mul_assoc]

theorem count_eq : L.count hf = (neutralOrder E L.seq.A E : ℂ) *
    degreeMass k G a (1 : geometricPoints k G →* ℂˣ) (fun _ => rfl) (Module.finrank k E) hf :=
  (L.count_eq_product hf).trans (L.distinguished.product_eq hf L.seq.A L.aux)

/-- Equality of normalized global counts is equivalent to equality of the
local degree masses when the two quotient neutral groups are isogenous. -/
theorem count_eq_iff [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType Y.hom]
    (R : GlobalProduct k H b E)
    (hg : GroupoidCardinality.IsFinite (DegreeTwists k H b (Module.finrank k E)))
    (q : finiteTypeIdentityComponent L.seq.A.toGrp ⟶ finiteTypeIdentityComponent R.seq.A.toGrp)
    [IsFinite q.hom.hom.left] [Surjective q.hom.hom.left] :
    L.count hf = R.count hg ↔
    degreeMass k G a (1 : geometricPoints k G →* ℂˣ) (fun _ => rfl) (Module.finrank k E) hf =
      degreeMass k H b (1 : geometricPoints k H →* ℂˣ) (fun _ => rfl) (Module.finrank k E) hg := by
  rw [count_eq, count_eq, neutralOrder_eq_of_isogeny E L.seq.A R.seq.A q E,
    mul_right_inj' (Nat.cast_ne_zero.mpr (neutralOrder_pos E R.seq.A E).ne')]

end GlobalProduct
end Langlands.Ngo.Nonstandard
