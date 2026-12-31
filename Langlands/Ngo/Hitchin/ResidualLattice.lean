import Langlands.Ngo.Hitchin.ResidualPoints
import Langlands.Ngo.Hitchin.DiscLoopFactors
import Langlands.Endoscopy.Weighted.DiscLoopMark

/-! # Lifting residual translators before the lattice quotient -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace ResidualProduct

variable {S : Scheme.{u}} (R : ResidualProduct S) (T : Over S)
  (L : Type v) (A : Type w) [Group L] [MulAction L A]

/-- Pointwise data of the two local quotients by a common free kernel. -/
structure LocalQuotient where
  groupMap : L →* (T ⟶ R.localGroup.X)
  spaceMap : A → (T ⟶ R.localSpace)
  group_surj : Function.Surjective groupMap
  space_surj : Function.Surjective spaceMap
  equivariant (l : L) (x : A) :
    spaceMap (l • x) = R.localAction.act (groupMap l) (spaceMap x)
  transitive (x y : A) (h : spaceMap x = spaceMap y) :
    ∃ l : L, groupMap l = 1 ∧ l • x = y
  free (l : L) (x : A) (h : groupMap l = 1) (fixes : l • x = x) : l = 1

namespace LocalQuotient

variable {R T L A} (D : R.LocalQuotient T L A)

/-- A residual transporter lifts uniquely between specified representatives. -/
def transporters (x y : A) : {l : L // l • x = y} ≃
    {d : T ⟶ R.localGroup.X // R.localAction.act d (D.spaceMap x) = D.spaceMap y} := by
  refine Equiv.ofBijective (fun l => ⟨D.groupMap l.val,
    (D.equivariant l.val x).symm.trans (congrArg D.spaceMap l.property)⟩) ⟨?_, ?_⟩
  · rintro ⟨l, hl⟩ ⟨m, hm⟩ h
    have eq : D.groupMap l = D.groupMap m := congrArg Subtype.val h
    apply Subtype.ext
    change l = m
    apply mul_inv_eq_one.mp
    apply D.free _ y
    · rw [map_mul, map_inv, eq, mul_inv_cancel]
    · rw [mul_smul, ← hm, inv_smul_smul, hl, hm]
  · rintro ⟨d, hd⟩
    obtain ⟨l, hl⟩ := D.group_surj d
    obtain ⟨k, hk, hy⟩ := D.transitive (l • x) y (by rw [D.equivariant, hl, hd])
    exact ⟨⟨k*l, (mul_smul k l x).trans hy⟩, Subtype.ext (by
      change D.groupMap (k*l) = d
      rw [map_mul, hk, one_mul, hl])⟩

/-- The frame comparison belonging to a fixed residual local translator. -/
abbrev FrameEquation (R : ResidualProduct S) {T : Over S}
    (z z' : T ⟶ R.framed.X) (d : T ⟶ R.localGroup.X) :=
  {m : T ⟶ R.frames.X // (m ≫ R.marking) * z = z' * (d ≫ R.glue)}

/-- Keep the original local translator and compare frames after gluing. -/
def labels (x y : A) (z z' : T ⟶ R.framed.X) :
    (Σ l : {l : L // l • x = y}, FrameEquation R z z' (D.groupMap l.val)) ≃
      R.Labels (D.spaceMap x) (D.spaceMap y) z z' := by
  let I := {d : T ⟶ R.localGroup.X // R.localAction.act d (D.spaceMap x) = D.spaceMap y}
  refine (Equiv.sigmaCongrLeft (β := fun d : I => FrameEquation R z z' d.val)
    (D.transporters x y)).trans ?_
  exact { toFun := fun p => ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
          invFun := fun p => ⟨⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

variable [Flat R.group.X.hom] [LocallyOfFinitePresentation R.group.X.hom]

/-- Classify quotient arrows without passing to orbits of the translators. -/
def arrows (x y : A) (z z' : T ⟶ R.framed.X) :
    (Σ l : {l : L // l • x = y}, FrameEquation R z z' (D.groupMap l.val)) ≃
      (R.point (D.spaceMap x) z ⟶ R.point (D.spaceMap y) z') :=
  (D.labels x y z z').trans (R.pointArrows _ _ _ _)

end LocalQuotient
end ResidualProduct

open TwistBaseChange DiscLoop FamilyDisc
open scoped HiggsPair
attribute [local instance] TwistBaseChange.action
variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  {J : CommGroupScheme C.left} (E : StabilizerEvaluation (G := G) b χ J.toGrp)
variable (q : ReferenceSections X R s δ a χ h P) (O : V.left.Opens)
variable [IsAffineHom G.X.hom]
  [IsAffineHom χ.left] [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

variable {S : Scheme.{u}} (B : ResidualProduct S) (T : Over S)

/-- Local quotient data for the original product of loop factors. -/
abbrev LoopQuotient :=
  letI := loopGroup X R s δ a (J := J)
  letI := loopAction X R s δ a χ h P E q O
  B.LocalQuotient T (LoopPicard X R s δ a J) (LoopSpringer X R s δ a χ h P q O)

variable {X R s δ a χ h P E q O B T}

namespace LoopQuotient

variable (D : LoopQuotient X R s δ a χ h P E q O B T)

/-- Image in the residual local group. -/
def project (l : LoopPicard X R s δ a J) : T ⟶ B.localGroup.X :=
  letI := loopGroup X R s δ a (J := J)
  letI := loopAction X R s δ a χ h P E q O
  D.groupMap l

/-- Image in the local Springer quotient. -/
def reduce (x : LoopSpringer X R s δ a χ h P q O) : T ⟶ B.localSpace :=
  letI := loopGroup X R s δ a (J := J)
  letI := loopAction X R s δ a χ h P E q O
  D.spaceMap x

theorem reduce_surjective : Function.Surjective D.reduce := by
  let := loopGroup X R s δ a (J := J)
  let := loopAction X R s δ a χ h P E q O
  exact D.space_surj

variable [Flat B.group.X.hom] [LocallyOfFinitePresentation B.group.X.hom]

/-- Arrow formula in the loop coordinates of `DiscLoopFactors`. -/
def quotientArrows
    (x y : LoopSpringer X R s δ a χ h P q O) (z z' : T ⟶ B.framed.X) :
    (Σ l : {l : LoopPicard X R s δ a J // loopSmul X R s δ a χ h P E q O l x = y},
      ResidualProduct.LocalQuotient.FrameEquation B z z' (D.project l.val)) ≃
      (B.point (D.reduce x) z ⟶ B.point (D.reduce y) z') := by
  letI := loopGroup X R s δ a (J := J)
  letI := loopAction X R s δ a χ h P E q O
  exact D.arrows x y z z'

end LoopQuotient

end Langlands.Ngo.Hitchin.DiscProduct
