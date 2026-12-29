import Langlands.Endoscopy.Weighted.RestrictedFrobenius
import Langlands.Endoscopy.Weighted.FrobeniusTruncation
import Langlands.Ngo.Counting.CoarseTwistsProof

/-! # Twisted Frobenius on a geometric truncation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory Ngo.Counting
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace FrobeniusCentralizer
variable {J : Type u} [CommGroup J] (A : FrobeniusCentralizer J)

/-- The principal group acting on truncated solutions. -/
abbrev Principal := A.principal.subgroupOf A.lifts

def principalFrob : A.Principal →* A.Principal where
  toFun a := ⟨⟨A.frob a.val.val, A.principal_le (A.stable a.property)⟩, A.stable a.property⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul _ _ _))

theorem principalFrob_bijective (hf : Function.Bijective A.frob)
    (hr : ∀ a, A.frob a ∈ A.principal → a ∈ A.principal) :
    Function.Bijective A.principalFrob := by
  constructor
  · intro a b hab
    exact Subtype.ext (Subtype.ext (hf.1 (congrArg (fun x : A.Principal => x.val.val) hab)))
  · intro a
    obtain ⟨b, hb⟩ := hf.2 a.val.val
    have h : b ∈ A.principal := hr b (hb.symm ▸ (show a.val.val ∈ A.principal from a.property))
    exact ⟨⟨⟨b, A.principal_le h⟩, h⟩, Subtype.ext (Subtype.ext hb)⟩

end FrobeniusCentralizer

namespace LangSubgroup
variable {J G : Type u} [CommGroup J] [Group G] (S : LangSubgroup G)
  (A : FrobeniusCentralizer J) (e : J →* G)

/-- Frobenius at the full integral level. -/
def frobCoset : G ⧸ S.integral → G ⧸ S.integral :=
  Quotient.map' S.frob fun g h hgh => by
    rw [QuotientGroup.leftRel_apply] at hgh ⊢
    rw [← map_inv, ← map_mul]
    exact S.stable _ hgh

theorem frobCoset_smul (g : G) (x : G ⧸ S.integral) :
    S.frobCoset (g • x) = S.frob g • S.frobCoset x := by
  induction x using QuotientGroup.induction_on with
  | _ h => exact congrArg QuotientGroup.mk (map_mul S.frob g h)

theorem frobCoset_bijective (hf : Function.Bijective S.frob)
    (hi : ∀ g, S.frob g ∈ S.integral → g ∈ S.integral) : Function.Bijective S.frobCoset := by
  let b := Equiv.ofBijective S.frob hf
  let q : (G ⧸ S.integral) ≃ (G ⧸ S.integral) := Quotient.congr b (by
    intro g h
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change g⁻¹ * h ∈ S.integral ↔ (S.frob g)⁻¹ * S.frob h ∈ S.integral
    rw [← map_inv, ← map_mul]
    exact ⟨S.stable _, hi _⟩)
  exact q.bijective

/-- The integral and truncation conditions on geometric cosets, invariant
under the principal group. -/
structure GeometricCut where
  keep : G ⧸ S.integral → Prop
  principal : ∀ a ∈ A.principal, ∀ x, keep (e a • x) ↔ keep x

namespace GeometricCut
variable {S A e} (D : S.GeometricCut A e)

/-- Retained geometric cosets before taking any fixed points. -/
@[ext] structure Point where
  val : G ⧸ S.integral
  retained : D.keep val

instance : MulAction A.Principal D.Point where
  smul a x := ⟨e a.val.val • x.val, (D.principal _ a.property _).mpr x.retained⟩
  one_smul x := by
    apply Point.ext
    change e 1 • x.val = x.val
    rw [map_one, one_smul]
  mul_smul a b x := by
    apply Point.ext
    change e (a.val.val * b.val.val) • x.val = e a.val.val • e b.val.val • x.val
    rw [map_mul, mul_smul]

abbrev Groupoid := ActionCategory A.Principal D.Point

/-- Conditions for the translate by `j` of Frobenius to act invertibly on
points and arrows. -/
structure Twist (j : J) : Prop where
  compat : ∀ a, S.frob (e a) = e (A.frob a)
  principal : Function.Bijective A.principalFrob
  cosets : Function.Bijective S.frobCoset
  preserve : ∀ x, D.keep (e j • S.frobCoset x) ↔ D.keep x

namespace Twist
variable {D} {j : J} (T : D.Twist j)

def scalars : A.Principal ≃* A.Principal := MulEquiv.ofBijective A.principalFrob T.principal

def points : D.Point ≃ D.Point :=
  let b : D.Point ≃ {x // D.keep x} :=
    ⟨fun x => ⟨x.val, x.retained⟩, fun x => ⟨x.val, x.property⟩, fun _ => rfl, fun _ => rfl⟩
  let f := (Equiv.ofBijective S.frobCoset T.cosets).trans (MulAction.toPerm (e j))
  b.trans ((f.subtypeEquiv (fun x => (T.preserve x).symm)).trans b.symm)

theorem points_val (x : D.Point) : (T.points x).val = e j • S.frobCoset x.val := rfl

theorem equivariant (a : A.Principal) (x : D.Point) :
    T.points (a • x) = T.scalars a • T.points x := by
  apply Point.ext
  change e j • S.frobCoset (e a.val.val • x.val) = e (A.frob a.val.val) • e j • S.frobCoset x.val
  rw [S.frobCoset_smul, T.compat, smul_smul, smul_smul, ← map_mul, ← map_mul, mul_comm j]

/-- The twist acts both on points and on principal arrows. -/
def functor : D.Groupoid ⥤ D.Groupoid := actionFrobenius T.scalars T.points T.equivariant

abbrev Fixed := TwistedPoint T.scalars T.points T.equivariant

/-- Geometric fixed structures are twisted points with their change of
trivialization arrows. -/
def readEquiv : Endofunctor.IsoAlgebra T.functor ≌ ActionCategory A.Principal T.Fixed := by
  have := readTwist_isEquivalence T.scalars T.points T.equivariant
  exact (readTwist T.scalars T.points T.equivariant).asEquivalence

end Twist
end GeometricCut
end LangSubgroup
end Langlands.Endoscopy.Weighted
