import Langlands.Endoscopy.Weighted.DiagramOrbitRefinementProof
import Langlands.Endoscopy.Weighted.LiePinnedSplitting
import Langlands.Endoscopy.Weighted.ClassDescent

/-! # The shifted diagram class as a refinement of rational orbits -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie RationalLie MulAction Unramified
open scoped _root_.CategoryTheory.MonObj TensorProduct GroupScheme.Lie.FieldLie

universe a s

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- The two rational base points and the central shift of a regular diagram.
    `X` is on the preimage of the Levi in the ambient cover. -/
structure ShiftedClass (p : DiagramPinned F K) (X : p.lie) where
  m : DiagramPinned F K
  a : DiagramPinned F K
  h : DiagramPinned F K
  b : DiagramPinned F K
  g : DiagramPinned F K
  n : DiagramPinned F K
  L : DiagramLieData m a h b g
  I : DiagramInnerData L p
  D : DiagramShiftData I n
  u : K ⊗[ℤ] b.datum.Y
  v : DiagramCenter K h.datum
  w : DiagramCenter K g.datum
  regular : ToralRegular (diagramToralPoint g.datum K (diagramSecondCoordinates K L.C (u, v, w)))
  Ybar : h.lie
  source : Ybar ∈ stableToralClass h.pin (L.barredPoint u v)
  origin : X ∈ stableToralClass p.pin (I.point (L.barredPoint u v))
  Zbar : g.lie
  central : IsDiagramCentralLie g.pin w Zbar
  Z : n.lie
  transports : D.Transports Zbar Z

namespace ShiftedClass

variable {p : DiagramPinned F K} {X : p.lie} (B : ShiftedClass p X)

abbrev locus := stableToralClass B.n.pin (B.D.point B.u B.v B.w)
abbrev basePoint := B.D.shift B.Z X
abbrev Index := lieClassIndices K B.n.group B.basePoint
abbrev π := rationalPoints.map B.D.f

variable [CharZero F] [IsAlgClosure F K]

theorem class_eq : B.I.classOf (stableToralClass B.h.pin (B.L.barredPoint B.u B.v)) =
    rationalStableOrbit (extend K p.group X) := by
  have hi := ((diagramInnerClass B.I).2.2 B.u B.v B.w B.regular).2.2.2 ⟨B.Ybar, B.source⟩
  exact hi.2.1.trans (p.stableToralClass_eq _ B.origin)

theorem shift_bij : Set.BijOn (B.D.shift B.Z) (rationalStableOrbit (extend K p.group X)) B.locus := by
  rw [← B.class_eq]
  exact ((diagramLeviShift B.D B.u B.v B.w B.regular B.Zbar B.central
    ⟨B.Ybar, B.source⟩).2.2 B.Z B.transports).2.1

theorem base_mem : B.basePoint ∈ B.locus :=
  B.shift_bij.mapsTo (show X ∈ rationalStableOrbit (extend K p.group X) from ⟨1, one_smul _ _⟩)

abbrev reps := lieClassPoint K B.n.group B.basePoint

/-- Coordinates of the unrefined class and a left inverse on the image of
    the central shift. These make sense for any indexing of the classes. -/
structure Presentation {G : Type a} [Group G] {J : Type s} (A : SCRefinement.{a,0,s} G J)
    (read : A.W → p.lie) where
  coord : B.n.lie → A.V
  mem : ∀ z ∈ B.locus, coord z ∈ A.C
  unshift : ∀ Y, read (A.pr (coord (B.D.shift B.Z Y))) = Y

theorem Presentation.lift {G : Type a} [Group G] {J : Type s} {A : SCRefinement.{a,0,s} G J}
    {read : A.W → p.lie} (P : B.Presentation A read) (Y : p.lie)
    (hY : Y ∈ rationalStableOrbit (extend K p.group X)) :
    ∃ z ∈ A.C, read (A.pr z) = Y :=
  ⟨_, P.mem _ (B.shift_bij.mapsTo hY), P.unshift Y⟩

/-- Projection and action on the actual Levi Lie algebras. -/
structure Projection where
  [act : MulAction (rationalPoints B.n.group) p.lie]
  pr : B.n.lie → p.lie
  restrict : ∀ (s : rationalPoints p.group) (y : p.lie), B.π s • y = s • y
  shift : ∀ (r : rationalPoints B.n.group) y, B.D.shift B.Z (r • y) = r • B.D.shift B.Z y
  equivariant : ∀ (r : rationalPoints B.n.group) y, pr (r • y) = r • pr y
  left : Function.LeftInverse pr (B.D.shift B.Z)
  stable : ∀ r : rationalPoints B.n.group, ∀ x ∈ B.locus, r • x ∈ B.locus
  index : (B.π.range ⊔ schemeCenterPoints B.n.group).FiniteIndex
  central : ∀ r ∈ schemeCenterPoints B.n.group, ∀ x : B.n.lie, r • x = x
  finite : Finite B.Index
  reps : LieOrbitRepresentatives (rationalPoints B.n.group) B.locus B.reps

theorem exists_projection [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Nonempty B.Projection := by
  obtain ⟨-, hs, ⟨hi, hc⟩, act, pr, hr, he, hp, hl, -, -, h⟩ :=
    diagramOrbitRefinement B.D B.u B.v B.w B.regular B.Zbar B.central B.Z B.transports
      ⟨B.Ybar, B.source⟩
  obtain ⟨hf, hX, -⟩ := h B.basePoint B.base_mem
  exact ⟨{
    act := act
    pr := pr
    restrict := hr
    shift := he
    equivariant := hp
    left := hl
    stable := hs
    index := hi
    central := hc
    finite := hf
    reps := hX }⟩

namespace Projection

variable {B} (A : B.Projection) {G : Type a} [Group G] (j : rationalPoints B.n.group →* G)
  (hj : Function.Injective j)

theorem right (z : B.n.lie) (hz : z ∈ B.locus) : B.D.shift B.Z (A.pr z) = z := by
  obtain ⟨Y, _, rfl⟩ := B.shift_bij.surjOn hz
  rw [A.left]

def refinement : SCRefinement.{a,0,0} G B.Index where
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
  X := B.reps
  stable := A.stable
  equivariant := A.equivariant
  injective := fun x hx y hy h => (A.right x hx).symm.trans
    ((congrArg (B.D.shift B.Z) h).trans (A.right y hy))
  reps := A.reps
  Z := schemeCenterPoints B.n.group
  central := A.central
  finite := A.index

def presentation : B.Presentation (A.refinement j hj) (fun y => y) where
  coord := id
  mem _ h := h
  unshift := A.left

/-- The element used in the shifted group class is the translate by the
    inverse of precisely the transporter indexing the refined Lie point. -/
theorem shift_point (c : Σ i, (A.refinement j hj).orbit i) :
    letI := A.act
    B.D.shift B.Z (scOrbitPoint B.π A.pr B.reps c) =
      (scOrbitTransporter B.π (B.reps c.1) c.2)⁻¹ • B.reps c.1 := by
  let := A.act
  dsimp only [scOrbitPoint]
  rw [A.shift, A.right _ (A.reps.mem _)]

end Projection
end ShiftedClass
end Langlands.Endoscopy.Weighted
