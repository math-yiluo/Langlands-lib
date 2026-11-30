import Langlands.Representation.Geometric.SelfIntersectionPiece

/-! # Naturality of the identity piece of the geometric lemma

The linear equivalence `selfPieceEquiv` between the graded piece of the geometric lemma at a
full self-intersection and the representation itself is natural: for a map `g : X ⟶ Y` of
smooth representations of `M(F)`, it carries the map induced by `g` on the graded pieces to
`g`. Both factors of the equivalence, evaluation at `1` on the trivial induction and the
identification of the trivial Jacquet module, commute with the maps induced by `g`.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k] [TopologicalSpace k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance selfPieceNaturalityPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

section FullJacquet

variable {P M U : GroupScheme (Spec (CommRingCat.of k))}

/-- The identification of a Jacquet module along a parabolic whose Levi is all of it is
natural. -/
theorem fullLeviJacquetEquiv_naturality (p : P ⟶ G) (l : M ⟶ P) (r : U ⟶ P)
    (hp : IsParabolicSubgroup p) (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
    (hl : IsRationalLeviSubgroup l) (hmul : IsIso (subgroupMultiplication l r)) [IsIso l]
    {π π' : SmoothRep.{0, u, v} ℂ (rationalPoints G)} (g : π ⟶ π')
    (w : letI := leviPointTopology l hl; (leviJacquetFunctor p l r hp hr hl hmul).obj π) :
    letI := leviPointTopology l hl
    fullLeviJacquetEquiv p l r hp hr hl hmul π'
        (SmoothRep.hom ((leviJacquetFunctor p l r hp hr hl hmul).map g) w) =
      SmoothRep.hom g (fullLeviJacquetEquiv p l r hp hr hl hmul π w) := by
  let := leviPointTopology l hl
  obtain ⟨x, rfl⟩ := Jacquet.Localization.mk_surjective π.representation (pointImage (r ≫ p)) 1 w
  rfl

end FullJacquet

variable {P M N : GroupScheme (Spec (CommRingCat.of k))}

namespace GeometricLemmaIntersectionDatum

variable {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P} {hp : IsParabolicSubgroup p}
  {hr : LeviSubgroup.IsGeometricUnipotentRadical r} {hl : IsRationalLeviSubgroup l}
  {hmul : IsIso (subgroupMultiplication l r)} {z : rationalPoints G}
  (D : GeometricLemmaIntersectionDatum p l r hp hr hl hmul p l r hp hr hl hmul z)

/-- Naturality of `selfPieceEquiv`: for `g : X ⟶ Y`, the equivalence carries the map induced
by `g` on the graded pieces to `g`. -/
theorem selfPieceEquiv_naturality [IsIso D.p']
    {X Y : letI := leviPointTopology l hl; SmoothRep.{0, u, v} ℂ (rationalPoints M)}
    (g : X ⟶ Y) (y : D.pieceFunctor.obj X) :
    letI := leviPointTopology l hl
    D.selfPieceEquiv Y ((D.pieceFunctor.map g).hom y) =
      SmoothRep.hom g (D.selfPieceEquiv X y) := by
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  let := leviPointTopology D.l' D.hl'
  let := leviPointTopology D.lQ' D.hlQ'
  have := D.isIso_l'_of_isIso_p'
  have := D.isIso_q'_of_isIso_p'
  have := D.isIso_lQ'_of_isIso_p'
  exact fullLeviJacquetEquiv_naturality D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul' g
    (isoParabolicInductionEquiv D.q' D.lQ' D.rQ' D.hq' D.hrQ' D.hlQ' D.hmulQ'
      ((SmoothRep.pullbackFunctor D.e).obj
        ((leviJacquetFunctor D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul').obj X)) y)

end GeometricLemmaIntersectionDatum

end Langlands.Aubert.General.RepresentedParabolic
