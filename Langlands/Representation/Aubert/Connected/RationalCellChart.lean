import Langlands.Representation.Aubert.Connected.StandardCell
import Langlands.Representation.Aubert.Connected.CellChart

/-! # Cell charts for rational parabolics -/

noncomputable section
open scoped Classical CategoryTheory.MonObj NNReal
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
universe u v
open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.Aubert.General.RationalPointFamily.Connected
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (K : Finset (SimpleRoot i ν))
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν K
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν K
local notation "opp" => opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ
local notation "closedN" => isClosed_oppositeUnipotent_localField i ζ

variable [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
attribute [local instance] rationalFaceLeviAffine rationalFaceLeviTopology

/-- The standard parabolic for induction and the opposite radical for restriction,
in the coordinates of the rational points of the standard Levi scheme. -/
def rationalStandardCellChart : CellChart (RationalPoint k G.X)
    (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
  let h := rationalStandardCell_hypotheses hG i ν hi hν K ζ hζ
  { P := parabolic i ν K
    M := levi i ν K
    N := unipotent i ν K
    Q := oppositeParabolic i ζ
    U := oppositeUnipotent i ζ
    d := std
    e := opp
    hN := closedU
    hU := closedN
    b := leviRationalPointHomeomorph i ν K
    hproj := h.1
    hPU := h.2.1
    hcof := h.2.2.1
    hmod := h.2.2.2 }

/-- The opposite parabolic for induction and the standard radical for restriction,
with exactly the same coordinates. -/
def rationalOppositeCellChart : CellChart (RationalPoint k G.X)
    (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
  let h := rationalOppositeCell_hypotheses hG i ν hi hν K ζ hζ
  { P := oppositeParabolic i ζ
    M := levi i ν K
    N := oppositeUnipotent i ζ
    Q := parabolic i ν K
    U := unipotent i ν K
    d := opp
    e := std
    hN := closedN
    hU := closedU
    b := leviRationalPointHomeomorph i ν K
    hproj := h.1
    hPU := h.2.1
    hcof := h.2.2.1
    hmod := h.2.2.2.1 }

theorem rationalStandardCellChart_subgroupUnit :
    (rationalStandardCellChart hG i ν hi hν K ζ hζ).subgroupUnit.{u,max (u+1) v} =
      rationalStandardCellUnit.{u,v} hG i ν hi hν K ζ hζ := rfl

theorem rationalOppositeCellChart_subgroupUnit :
    (rationalOppositeCellChart hG i ν hi hν K ζ hζ).subgroupUnit.{u,max (u+1) v} =
      rationalOppositeCellUnit.{u,v} hG i ν hi hν K ζ hζ := rfl

end Langlands.Aubert.General.RationalPointFamily.Connected
