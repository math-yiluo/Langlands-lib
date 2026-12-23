import Langlands.Endoscopy.Weighted.ShiftedRefinement
import Langlands.Endoscopy.Weighted.LieRationalRow

/-! # Covering orbits at a prescribed ordinary representative -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass.Projection

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie RationalLie Unramified
open scoped _root_.CategoryTheory.MonObj TensorProduct GroupScheme.Lie.FieldLie

universe a

variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
  {p : DiagramPinned F K} {X : p.lie} {B : ShiftedClass p X}
  (A : B.Projection) {G : Type a} [Group G] (j : rationalPoints B.n.group →* G)
  {x : B.n.lie}

/-- The projection has exactly the covering stable orbit as its image. -/
theorem image_eq : A.pr '' B.locus = rationalStableOrbit (extend K p.group X) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := B.shift_bij.surjOn hz
    rwa [A.left]
  · exact fun hy => ⟨_, B.shift_bij.mapsTo hy, A.left y⟩

/-- Keep the original orbit indices even when the chosen ordinary
representative is only propositionally equal to the translated point. -/
def refinementAt (hx : B.basePoint = x) (hj : Function.Injective j) :
    SCRefinement.{a,0,0} G (lieClassIndices K B.n.group x) where
  R := rationalPoints B.n.group
  S := rationalPoints p.group
  V := B.n.lie
  W := p.lie
  actSC := A.act
  incl := j
  incl_injective := hj
  π := B.π
  C := B.locus
  pr := A.pr
  X := lieClassPoint K B.n.group x
  stable := A.stable
  equivariant := A.equivariant
  injective := (A.refinement j hj).injective
  reps := by subst x; exact A.reps
  Z := schemeCenterPoints B.n.group
  central := A.central
  finite := A.index

def presentationAt (hx : B.basePoint = x) (hj : Function.Injective j) :
    B.Presentation (A.refinementAt j hx hj) (fun y => y) where
  coord := id
  mem _ h := h
  unshift := A.left

abbrev Indices (B : ShiftedClass p X) (x : B.n.lie) :=
  Σ i, SCOrbitIndex B.π (lieClassPoint K B.n.group x i)

/-- Representatives upstairs are independent of the embedding downstairs. -/
def point (x : B.n.lie) (c : Indices B x) : p.lie :=
  letI := A.act
  scOrbitPoint B.π A.pr (lieClassPoint K B.n.group x) c

theorem shift_pointAt (hx : B.basePoint = x) (c : Indices B x) :
    B.D.shift B.Z (A.point x c) =
      (scOrbitTransporter B.π (lieClassPoint K B.n.group x c.1) c.2)⁻¹ •
        lieClassPoint K B.n.group x c.1 := by
  subst x
  exact A.shift_point (MonoidHom.id _) Function.injective_id c

/-- The ordinary indices refined by the cosets give each rational
orbit in the geometric covering orbit exactly once. -/
theorem cover_reps (hx : B.basePoint = x) :
    LieOrbitRepresentatives (rationalPoints p.group)
      (rationalStableOrbit (extend K p.group X)) (A.point x) := by
  let R := A.refinementAt (MonoidHom.id _) hx Function.injective_id
  have h := R.representatives (MulEquiv.refl (rationalPoints p.group))
    (Function.Embedding.refl p.lie) A.restrict (Equiv.refl _) (A.point x) (fun _ => rfl)
  change LieOrbitRepresentatives _ (id '' (A.pr '' B.locus)) (A.point x) at h
  rwa [Set.image_id, A.image_eq] at h

end Langlands.Endoscopy.Weighted.ShiftedClass.Projection
