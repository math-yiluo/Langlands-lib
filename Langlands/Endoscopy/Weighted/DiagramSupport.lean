import Langlands.Endoscopy.Weighted.GeometricLevi
import Langlands.Endoscopy.Weighted.RamifiedSupport
import Langlands.Endoscopy.Weighted.DiagramRemoval

/-! # Support at the prime-to-residue-characteristic part of a diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CharZeroLocalField CentralProjection

universe v w e k a b d s m o

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local instance diagramTopology (G : GroupScheme (Spec (CommRingCat.of F))) :
    TopologicalSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) :=
  let A := CommAlgCat.of F (SeparableClosure F)
  letI : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
  G.affinePointsTopologicalSpace A

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

variable {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type o}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {J : Type m} [Group J] [TopologicalSpace J]

/-- A realization of matching rows by rational diagrams in the twisted Levi. -/
structure DiagramLevi (P : InducedRegular.{a,b,d,0,e,0} F) (R : CompactOrigin P.R J)
    (O : DiagramOrigin Z B) where
  coordinates : LeviCoordinates (G := D.G.affinePoints 𝔸) P R B O.δ
  target : P.L.X' → D.H.affinePoints 𝔸
  source_rational : ∀ x : P.L.X, Z.Rational ((B.chart O.δ).symm (coordinates.geometric x))
  target_rational : ∀ x : P.L.X', Z.RationalH (target x)
  frame : ∀ (k : P.L.Diagram) (x : P.L.X) (y : P.L.X'),
    P.L.U.diagram k y x → ∃ T : DiagramFrame D, T.Joins O (target y) (coordinates.geometric x)

/-- The compact decomposition and commutative centralizer at a regular argument. -/
structure DiagramJordan (D : DiagramReference F) (gamma : D.H.affinePoints 𝔸) where
  unipotent : D.H.affinePoints 𝔸
  ε : D.H.affinePoints 𝔸
  product : gamma = unipotent * ε
  commute : Commute unipotent ε
  compact : IsCompactElement gamma
  centralizer : IsMulCommutative (Subgroup.centralizer ({gamma} : Set _))
  rational : ∀ σ : Γ, σ • unipotent = unipotent
  top : IsTopUnipotent (residueChar F) unipotent
  torsion : DiagramTorsion (residueChar F) ε

variable {P : InducedRegular.{a,b,d,0,e,0} F} {R : CompactOrigin P.R J}
  {O : DiagramOrigin Z B} {j : P.L.rows.regular}

namespace DiagramLevi
variable (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O)

def geometric (hd : DiagramRemovalStatement.{0,o}) :
    GeometricLevi (D := D) (Z := Z) (B := B) P R O where
  coordinates := C.coordinates
  target := C.target
  source_rational := C.source_rational
  target_rational := C.target_rational
  pair k x y h := (C.frame k x y h).elim fun T ht => (hd O _).1 T _ ht

variable (Q : DiagramJordan D (C.target (P.L.q j.val)))

theorem of_empty (hd : DiagramRemovalStatement.{0,o}) (he : O.diagramLocus Q.ε = ∅) :
    RamifiedTransfer.{v,w,e,k,a,b,d,s} P j := by
  intro i l h
  have hz := ((hd O _).2 _ _ Q.product Q.commute Q.compact Q.centralizer
    Q.rational Q.top Q.torsion).2 he
  have hx : C.coordinates.geometric (P.L.p i) ∈ O.diagramLocus (C.target (P.L.q j.val)) :=
    C.frame l _ _ h
  rw [hz] at hx
  exact hx.elim

/-- Lift in the same torus frame as the original match. The remaining
twisted point has prime-to-residue-characteristic torsion coordinate. -/
structure Removed (δ : X) where
  T : DiagramFrame D
  joined : T.Joins O (C.target (P.L.q j.val)) δ
  x : affinePoints T.W.toGrp 𝔸
  rational : ∀ σ : Γ, σ • x = x
  image : affinePointsTarget T.W.toGrp (T.w ≫ T.π ≫ T.b) 𝔸 x = Q.unipotent
  residual : T.Joins O Q.ε (B.left (affinePointsTarget T.W.toGrp (T.w ≫ T.s) 𝔸 x)⁻¹ δ)
  torsion : DiagramTorsion (residueChar F) (diagramTwistedCoordinate B O.δ
    (B.left (affinePointsTarget T.W.toGrp (T.w ≫ T.s) 𝔸 x)⁻¹ δ))

theorem removed (hd : DiagramRemovalStatement.{0,o}) {i l}
    (h : P.L.U.diagram l (P.L.q j.val) (P.L.p i)) :
    Nonempty (C.Removed Q (C.coordinates.geometric (P.L.p i))) := by
  obtain ⟨T, ht⟩ := C.frame l _ _ h
  obtain ⟨x, hr, hi, he, htor⟩ := ((hd O _).2 _ _ Q.product Q.commute Q.compact Q.centralizer
    Q.rational Q.top Q.torsion).1 T _ ht
  exact ⟨T, ht, x, hr, hi, he, htor⟩

theorem ramified (hd : DiagramRemovalStatement.{0,o})
    (build : ∀ i, C.Removed Q (C.coordinates.geometric (P.L.p i)) →
      ∀ g, P.R.space.conj g (P.L.incl (P.L.p i)) ∈ P.R.coset →
      ∃ T : CoverPresentation.{v,w,e,k,a,b,d,s} P j, T.Ramified) :
    RamifiedTransfer.{v,w,e,k,a,b,d,s} P j := by
  intro i l h
  exact (C.removed Q hd h).elim (build i)

end DiagramLevi
end Langlands.Endoscopy.Weighted.Unramified
