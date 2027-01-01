import Langlands.Representation.Aubert.Connected.InductionDual
import Langlands.Representation.Aubert.Connected.RationalCellChart
import Langlands.Representation.Aubert.Connected.StableCell

/-! # Stable lifts for the standard and opposite rational charts -/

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

local notation "DS" => rationalStandardCellChart hG i ν hi hν K ζ hζ
local notation "DO" => rationalOppositeCellChart hG i ν hi hν K ζ hζ
local notation "χ" => CommGroupScheme.groupHom ζ ≫ i

include hG hi hν hζ in
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom] in
omit [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)] in
private theorem standard_dynamic :
    levi i ν K = (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) ∧
    unipotent i ν K = (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) := by
  let := hi.isSplitSubtorus.mono
  have hStd := (standardCocharacter k G hG T i hi ν hν (rootSet i ν K)
    (rootSet_subset i ν K)).2 ζ hζ
  change (standardLevi i ν (rootSet i ν K)).carrier (Over.mk (𝟙 _)) = _ ∧
    (standardUnipotent i ν (rootSet i ν K)).carrier (Over.mk (𝟙 _)) = _
  rw [hStd.2.1, hStd.2.2]
  exact ⟨rfl, rfl⟩

/-- Stable lifts for the Jacquet functor along the opposite radical, dual
to standard Jacquet restriction. -/
def standardStable : (DS).Stable.{u,max (u+1) v} := by
  let := hG.smooth
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  have hd := standard_dynamic hG i ν hi hν K ζ hζ
  refine Classical.choice (CellChart.nonempty_stable_of_dynamic.{u,max (u+1) v}
    (DS) hG χ rfl hd.1 hd.2 ?_)
  intro m
  rw [mul_comm]
  exact rationalOppositeHaarReciprocity k G hG T i hi ν hν standardCocharacter K
    (closedU) ζ hζ m

/-- Stable lifts for the Jacquet functor along the standard radical, dual
to opposite Jacquet restriction. -/
def oppositeStable : (DO).Stable.{u,max (u+1) v} := by
  let := hG.smooth
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  have hd := standard_dynamic hG i ν hi hν K ζ hζ
  refine Classical.choice (CellChart.nonempty_stable_of_dynamic.{u,max (u+1) v}
    (DO) hG (Dynamic.inverseCocharacter χ) ?_ ?_ rfl ?_)
  · rw [Dynamic.inverseCocharacter_inverseCocharacter]
    exact hd.2
  · rw [Dynamic.centralizer_inverseCocharacter]
    exact hd.1
  · exact rationalOppositeHaarReciprocity k G hG T i hi ν hν standardCocharacter K
      (closedU) ζ hζ

/-- The standard comparison obtained by specializing the general open-cell theorem. -/
def standardCellComparisonOf (h : CellSecondAdjunctionStatement.{u,max (u+1) v}) :
    (standardStable.{u,v} hG i ν hi hν K ζ hζ).Comparison (standardDual.{u,v} hG i ν hi hν K) := by
  let : MeasurableSpace (RationalPoint k G.X) := borel _
  exact Classical.choice ((standardStable.{u,v} hG i ν hi hν K ζ hζ).nonempty_comparison
    (standardDual.{u,v} hG i ν hi hν K) h ⊤ (standardIntegralDuality.{u,v} hG i ν hi hν K).choose
    (standardDual_integral.{u,v} hG i ν hi hν K))

/-- The opposite comparison obtained by specializing the general open-cell theorem. -/
def oppositeCellComparisonOf (h : CellSecondAdjunctionStatement.{u,max (u+1) v}) :
    (oppositeStable.{u,v} hG i ν hi hν K ζ hζ).Comparison
      (oppositeDual.{u,v} hG i ν hi hν K ζ hζ) := by
  let : MeasurableSpace (RationalPoint k G.X) := borel _
  exact Classical.choice ((oppositeStable.{u,v} hG i ν hi hν K ζ hζ).nonempty_comparison
    (oppositeDual.{u,v} hG i ν hi hν K ζ hζ) h ⊤
    (oppositeIntegralDuality.{u,v} hG i ν hi hν K ζ hζ).choose
    (oppositeDual_integral.{u,v} hG i ν hi hν K ζ hζ))

/- On the literal subgroup no coordinates are required in the conclusion. -/
omit [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom] in
theorem exists_standardCellAdjunction_of (h : CellSecondAdjunctionStatement.{u,max (u+1) v}) :
    ∃ a : normalizedInductionFunctor.{u,max (u+1) v} (std) (closedU) ⊣
      jacquetFunctor.{u,max (u+1) v} (opp) (closedN),
        a.unit = rationalStandardCellUnit.{u,v} hG i ν hi hν K ζ hζ := by
  let := (aubertLeviScheme_isConnectedReductive hG i ν hi hν K).isAffineHom
  let c := standardCellComparisonOf.{u,v} hG i ν hi hν K ζ hζ h
  exact ⟨c.adj, c.unit⟩

omit [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom] in
theorem exists_oppositeCellAdjunction_of (h : CellSecondAdjunctionStatement.{u,max (u+1) v}) :
    ∃ a : normalizedInductionFunctor.{u,max (u+1) v} (opp) (closedN) ⊣
      jacquetFunctor.{u,max (u+1) v} (std) (closedU),
        a.unit = rationalOppositeCellUnit.{u,v} hG i ν hi hν K ζ hζ := by
  let := (aubertLeviScheme_isConnectedReductive hG i ν hi hν K).isAffineHom
  let c := oppositeCellComparisonOf.{u,v} hG i ν hi hν K ζ hζ h
  exact ⟨c.adj, c.unit⟩

end Langlands.Aubert.General.RationalPointFamily.Connected
