import Langlands.Endoscopy.Weighted.LeviPowers
import Langlands.Endoscopy.Weighted.DiagramCompactness

/-! # Noncompact support from the geometric torus equation -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified

open GroupScheme CentralProjection

universe v w e k a b d s t u z r h l m o

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local instance geometricTopology (G : GroupScheme (Spec (CommRingCat.of F))) :
    TopologicalSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) :=
  let A := CommAlgCat.of F (SeparableClosure F)
  letI : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
  G.affinePointsTopologicalSpace A

section Levi
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type o}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {J : Type m} [Group J] [TopologicalSpace J]

/-- Geometric coordinates of the rational twisted Levi and its endoscopic
space, using the same central cocycle as the reference diagram. -/
structure GeometricLevi (P : InducedRegular.{a,b,d,0,e,0} F) (R : CompactOrigin P.R J)
    (O : DiagramOrigin Z B) where
  coordinates : LeviCoordinates (G := D.G.affinePoints 𝔸) P R B O.δ
  target : P.L.X' → D.H.affinePoints 𝔸
  source_rational : ∀ x : P.L.X, Z.Rational ((B.chart O.δ).symm (coordinates.geometric x))
  target_rational : ∀ x : P.L.X', Z.RationalH (target x)
  pair : ∀ (k : P.L.Diagram) (x : P.L.X) (y : P.L.X'),
    P.L.U.diagram k y x → O.GeometricPair (target y) (coordinates.geometric x)

variable {P : InducedRegular.{a,b,d,0,e,0} F} {R : CompactOrigin P.R J} {O : DiagramOrigin Z B}

theorem GeometricLevi.compact (C : GeometricLevi (D := D) (Z := Z) (B := B) P R O)
    (hd : DiagramCompactnessStatement.{0,o,m,a}) {k : P.L.Diagram} {x : P.L.X} {y : P.L.X'}
    (h : P.L.U.diagram k y x) (hx : IsCompactElement (R.x (P.L.incl x))) :
    IsCompactElement (C.target y) := by
  obtain ⟨n, hn, hh⟩ := C.coordinates.common
  obtain ⟨r, hr, hr'⟩ := hh x
  exact ((hd O _ _ (C.pair k x y h)).2.2 (J := J)).1
    (R.i.comp P.M.subtype) C.coordinates.f (LeviCoordinates.closed (P := P) R)
    C.coordinates.continuous _ n hn r hr hr' hx

end Levi

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular} {N : ℕ}
  {D : DiagramReference U.F} {Z : DiagramCentralCocycle D} {X : Type o}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of U.F (SeparableClosure U.F))) X}
  {J : Type m} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  {R : CompactOrigin P.R J} {O : DiagramOrigin Z B}

/-- A noncompact geometric parameter gives the excluded case for the
regular comparison, including all nodes in stable subtraction. -/
theorem GeometricLevi.excluded (C : GeometricLevi (D := D) (Z := Z) (B := B) P R O)
    (hd : DiagramCompactnessStatement.{0,o,m,a})
    (aux : ∀ n, ∃ A : AuxiliaryArgument.{e,a,b,d,t} P j n,
      Nonempty (AuxiliaryArgument.Projection.{e,a,b,d,t,h,l,0} A (C.target (P.L.q j.val))))
    (hn : ¬ IsCompactElement (C.target (P.L.q j.val))) :
    Nonempty (RegularGeometry.{v,w,e,k,a,b,d,s,t,u,z,r} U P j N) :=
  RegularGeometry.of_noncompact R (fun _ _ => C.compact hd) aux hn

end Langlands.Endoscopy.Weighted.Unramified
