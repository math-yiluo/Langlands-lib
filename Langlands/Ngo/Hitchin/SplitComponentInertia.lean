import Langlands.Ngo.Hitchin.SplitComponent

/-! # Local inertia groups on the marked component -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
universe u v w

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
open ComponentDeck SemidirectProduct

namespace SplitComponent

attribute [local instance] noeth

variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
  {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  {π : T ⟶ C} {F : DeckSections P H φ} {α : SchemeAction H T} {hπ : α.IsInvariant π}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {L : Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ)}
  (A : SplitComponent X π F α hπ a t r L)

/-- Points of the marked component above the nonregular locus. -/
def exceptional (rs : C.left.Opens) : Set (part A.point) :=
  {y | A.projection.left y ∉ regularOpen X rs a}

/-- Stabilizer of a point among the deck transformations preserving the marked component. -/
def stabilizerAt (y : part A.point) : Subgroup L.2 where
  carrier := {g | (underlyingAction A.deck g).asIso.hom y = y}
  one_mem' := aut_one_hom_apply _ _
  mul_mem' {g h} hg hh := (aut_mul_hom_apply _ g h y).trans
    ((congrArg (underlyingAction A.deck g).asIso.hom hh).trans hg)
  inv_mem' {g} hg := (congrArg (underlyingAction A.deck g⁻¹).asIso.hom hg.symm).trans
    (aut_inv_hom_apply _ g y)

/-- The subgroup of the Weyl group fixing a point on the marked component. -/
def weylInertiaAt (y : part A.point) : Subgroup W :=
  ((A.stabilizerAt y).map L.2.subtype).comap inl

end SplitComponent

attribute [local instance] SplitComponent.noeth

/-- On a marked component meeting the regular locus, the points above its
complement are closed and finite in number. Their stabilizers lie in the
Weyl factor and generate the inertia subgroup of the monodromy pair. -/
def SplitComponentInertiaStatement : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom]
    {T C P : Over X.left} {H : GroupScheme X.left}
    {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
    (rs : C.left.Opens) (π : T ⟶ C) [IsFinite π.left] [IsFinite P.hom]
    [Etale (π.left ∣_ rs)] [Etale P.hom]
    (F : DeckSections P H φ) (α : SchemeAction H T) (hπ : α.IsInvariant π),
    SimplyTransitiveOver X rs π α → F.IsSplitting →
    ∀ {k : Type u} [Field k] [IsAlgClosed k] {s : Spec (.of k) ⟶ B}
    (a : Parameter X C (Over.mk s)) (t : Spec (.of k) ⟶ T.left) (r : Spec (.of k) ⟶ P.left),
    Set.range (t ≫ π.left) ⊆ rs →
    ∀ (L : Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ))
      (A : SplitComponent X π F α hπ a t r L),
      (A.exceptional rs).Finite ∧
      (∀ y ∈ A.exceptional rs, IsClosed ({y} : Set (part A.point))) ∧
      Set.SurjOn A.projection.left (A.exceptional rs)
        (regularOpen X rs a : Set (family X (Over.mk s)).left)ᶜ ∧
      (∀ y ∈ A.exceptional rs, (A.stabilizerAt y).map L.2.subtype =
        (A.weylInertiaAt y).map inl) ∧
      L.1 = ⨆ y : A.exceptional rs, (A.weylInertiaAt y.val).map inl

end Langlands.Ngo.Hitchin
