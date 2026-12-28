import Langlands.Endoscopy.Weighted.CoverTorusProduct
import Langlands.Endoscopy.Weighted.CoverTorusReduction
import Langlands.Endoscopy.Weighted.PinnedStableComparison
import Langlands.Endoscopy.Weighted.RegularCoverProof

/-! # Pinned descent with one integral torus pair per twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie CentralProjection SimultaneousTransfer Nonstandard
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v e a b d s u l z a' b' i' j' k t r

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {p : ℕ} {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular}

namespace PinnedStandardFamily
variable {C : CompactLieData.{0,u,l,z,a',b',i',j',k} U p}
  (A : PinnedStandardFamily.{v,e,a,b,d,s,u,l,z,a',b',i',j',k} P j C)

/-- Integral torus models for a single unrefined representative at one twist. -/
structure IntegralTori (y : Fin A.n) where
  x : A.J
  red : CoverReduction ((A.position y).Cv.πD ≫ (A.position y).Cv.d)
    (A.position y).C.model (A.position y).torus.S
  levels : red.GoodTorusReduction
    ((((A.position y).shifted.geometry A.W.ω 1).chart x).compactImage)

variable {A}

theorem IntegralTori.ratio {y : Fin A.n} (B : A.IntegralTori y) : A.ratio y = 1 := by
  let R := ((A.position y).shifted.geometry A.W.ω 1).chart B.x
  rw [PinnedStandardFamily.ratio, ← (A.transfer y).classRatio_eq A.W B.x]
  exact (R.torusProduct_mass B.red (A.W.arrangement (A.position y).L)).2.2.trans
    (B.levels.ratio (R.center_le_compactImage B.red) R.compactImage_compact)

theorem coefficient_one (h : ∀ y, Nonempty (A.IntegralTori y)) : A.coefficient = 1 := by
  rw [A.coefficient_of_constant 1 (fun y => (h y).some.ratio)]
  simp

end PinnedStandardFamily

namespace CompactRegular.PinnedExpansion
open ValuativeRel
open private model_charP from Langlands.Endoscopy.Weighted.RegularCoverProof

variable {C : CompactRegular.{0,u,e,z,0,0,e,e,k,a,b,d,e,0} U
    (ringChar (LocalField.ResidueField U.F)) P}
  (B : PinnedExpansion.{v,e,a,b,d,s,u,e,z,0,0,e,e,k,t} C j)

/-- A common bound and the actual local Lie models at every node of the tower. -/
structure LocalComparison (N : ℕ) where
  main : CompactLieData.LocalModels.{u,e,z,0,0,e,e,k,r} C.main N
  node : ∀ n, CompactLieData.LocalModels.{u,e,z,0,0,e,e,k,r} (C.node n) N

namespace LocalComparison
variable {N : ℕ} (M : LocalComparison.{e,a,b,d,u,z,k,r} (C := C) N)

def StandardSource : Prop := M.main.StandardSource ∧ ∀ n, (M.node n).StandardSource
def PairedSource : Prop := M.main.PairedSource ∧ ∀ n, (M.node n).PairedSource

variable (h2 : 2 < ringChar (LocalField.ResidueField U.F))
  (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField U.F)))
  (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r})
  (hs : M.StandardSource) (hn : M.PairedSource)

include h2 hg H hs hn

omit [CharZero U.F] in
theorem lie : C.standard ∧ C.nonstandard := by
  have hm := M.main.specialize h2 hg H hs.1 hn.1
  have ha n := (M.node n).specialize h2 hg H (hs.2 n) (hn.2 n)
  exact ⟨⟨hm.1, fun n => (ha n).1⟩, ⟨hm.2, fun n => (ha n).2⟩⟩

/-- In the good reduction case a single pair per twist suffices at the main
argument and at each auxiliary translate, irrespective of the twist counts. -/
theorem identity_of_integral_tori
    (hm : ∀ y, Nonempty (B.main.IntegralTori y))
    (ha : ∀ n y, Nonempty ((B.lift n).family.IntegralTori y)) :
    (P.sums j).endoscopic = (P.sums j).transferred := by
  let _ := model_charP U
  obtain ⟨h₁,h₂⟩ := M.lie h2 hg H hs hn
  exact B.identity hg.1 h₁ h₂ fun n =>
    (PinnedStandardFamily.coefficient_one (ha n)).trans
      (PinnedStandardFamily.coefficient_one hm).symm

end LocalComparison
end CompactRegular.PinnedExpansion
end Unramified
end Langlands.Endoscopy.Weighted
