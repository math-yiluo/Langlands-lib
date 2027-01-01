import Langlands.Representation.Aubert.Connected.CellChart
import Langlands.Representation.Aubert.Connected.CellSecondAdjunctionStatement
import Langlands.Representation.Aubert.General.AlternatingOperator
import Langlands.Representation.Aubert.General.RationalUnipotentRegularity
import Langlands.Representation.Exponents.LeviJacquetContragredientDynamic
import Langlands.Representation.Exponents.UniformCompressionStabilization

/-! # Stable lifts and the Frobenius chain for a cell chart -/

noncomputable section
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry MeasureTheory
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
universe u v

namespace Langlands.Aubert.General.CellChart
open SmoothRep

section
variable {G B : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [Group B] [TopologicalSpace B] (D : CellChart G B)

/-- Stable lift data with the contraction element, the duality map and the two
regularity properties needed to compare units on the literal Levi subgroup. -/
structure Stable where
  g : G
  central : ∀ m ∈ D.M, m * g = g * m
  basis : Jacquet.HasOppositeIwahoriContractionBasis D.U D.M D.N g
  dual : contragredientFunctor.{0,u,max u v} ⋙ jacquetFunctor.{u,max u v} D.e D.hU ≅
    (jacquetFunctor.{u,max u v} D.d D.hN).op ⋙ contragredientFunctor
  stable : IsStableLiftDuality.{u,max u v} D.U D.M D.N D.hU D.hN
    D.e.levi_le_normalizer D.d.levi_le_normalizer g dual
  unimodular : IsUnimodularModulus D.N D.hN
  exactRes : PreservesShortExact (jacquetFunctor.{u,max u v} D.e D.hU)

variable {D} (s : D.Stable.{u,v})
  (C : (normalizedInductionFunctor.{u,max u v} D.d D.hN).op ⋙ contragredientFunctor ≅
    contragredientFunctor ⋙ normalizedInductionFunctor.{u,max u v} D.d D.hN)

/-- The chain on all smooth representations, using `C` for induction
and the stable lift map for Jacquet restriction. -/
def Stable.chain :
    normalizedInductionFunctor.{u,max u v} D.d D.hN ⋙ contragredientFunctor.rightOp ⊣
      contragredientFunctor ⋙ jacquetFunctor.{u,max u v} D.e D.hU :=
  frobeniusChainAdjunction (L := normalizedInductionFunctor.{u,max u v} D.d D.hN)
    (R := jacquetFunctor.{u,max u v} D.e D.hU)
    (firstAdjointnessAdjunction.{u,v} D.d D.hN s.unimodular) C s.dual

/-- A second adjunction with prescribed unit, together with the *same* scalar
for comparison with the chain at every object. -/
structure Stable.Comparison where
  adj : normalizedInductionFunctor.{u,max u v} D.d D.hN ⊣ jacquetFunctor.{u,max u v} D.e D.hU
  unit : adj.unit = D.subgroupUnit.{u,v}
  scalar : ℂˣ
  compare : ∀ A : SmoothRep.{0,u,max u v} ℂ D.M,
    adj.unit.app A ≫ (jacquetFunctor.{u,max u v} D.e D.hU).map
        (bidualHom.{0,u,max u v} ((normalizedInductionFunctor D.d D.hN).obj A)) =
      (scalar : ℂ) • (s.chain C).unit.app A

/-- Specialize the general cell assertion to the chosen Haar measure. -/
theorem Stable.nonempty_comparison (h : CellSecondAdjunctionStatement.{u,v})
    (S : Subgroup G) [MeasurableSpace S] (vol : Measure S)
    (hC : IsNaturalIntegralDuality.{u,max u v} D.d D.hN S vol C) :
    Nonempty (s.Comparison C) := by
  let : MeasurableSpace D.U := borel _
  let : BorelSpace D.U := ⟨rfl⟩
  let : LocallyCompactSpace D.U := D.hU.locallyCompactSpace
  obtain ⟨a, ha, c, hc⟩ := h D.d D.hN s.unimodular D.hU D.e.levi_le_normalizer
    D.hproj D.hPU D.hcof D.hmod s.exactRes S vol C hC s.g s.basis s.dual s.stable Measure.haar
  exact ⟨a, ha, c, hc⟩

variable {s C}

/-- Transfer the prescribed adjunction to the coordinates of the chart. -/
def Stable.Comparison.inChart (a : s.Comparison C) : D.ind.{u,v} ⊣ D.res.{u,v} :=
  D.inChart a.adj

theorem Stable.Comparison.inChart_unit (a : s.Comparison C) :
    a.inChart.unit = D.unit.{u,v} := D.inChart_unit _ a.unit

end

open RationalPointFamily GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {B : Type u} [Group B] [TopologicalSpace B]
local instance : TopologicalSpace (RationalPoint k G.X) := pointTopology
variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]

/-- Stable lifts from a cocharacter and reciprocity of the two radical moduli. -/
theorem nonempty_stable_of_dynamic (D : CellChart (RationalPoint k G.X) B)
    (hG : IsConnectedReductive G) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (hU : D.U = (Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier (Over.mk (𝟙 _)))
    (hM : D.M = (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)))
    (hN : D.N = (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)))
    (hrec : ∀ m : D.M, HaarModulus.closedRestrictCharacter D.U D.hU D.M
        D.e.levi_le_normalizer m *
      HaarModulus.closedRestrictCharacter D.N D.hN D.M D.d.levi_le_normalizer m = 1) :
    Nonempty D.Stable.{u,v} := by
  obtain ⟨g, hc, hb, Ψ, hΨ⟩ := exists_isStableLiftDuality_of_dynamic
    uniformCompressionStabilization.{u,max u v} hG χ D.U D.M D.N hU hM hN
    D.hU D.hN D.e.levi_le_normalizer D.d.levi_le_normalizer hrec
  have hu : Jacquet.Localization.IsLimitOfCompactSubgroups D.U := by
    rw [hU]
    exact BruhatTits.dynamicUnipotent_isLimitOfCompactSubgroups
      BruhatTits.dynamicUnipotentCompactOpenContainment k G hG _
  have hn : Jacquet.Localization.IsLimitOfCompactSubgroups D.N := by
    rw [hN]
    exact BruhatTits.dynamicUnipotent_isLimitOfCompactSubgroups
      BruhatTits.dynamicUnipotentCompactOpenContainment k G hG _
  exact ⟨g, hc, hb, Ψ, hΨ, isUnimodularModulus_of_isLimitOfCompactSubgroups _ D.hN hn,
    fun f g hfg => jacquetFunctor_map_isShortExact D.e D.hU hu f g hfg⟩

end Langlands.Aubert.General.CellChart
