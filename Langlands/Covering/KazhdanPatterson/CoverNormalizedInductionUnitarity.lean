import Langlands.Analysis.Local.ProductModularCharacter
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Representation.Aubert.General.NormalizedInductionUnitarity
import Langlands.Representation.Aubert.General.SemidirectModularCharacter
import Langlands.Representation.Induction.ClosedSemidirectDecomposition
import Langlands.Covering.KazhdanPatterson.CoverModularCharacter

/-! # Unitarity of normalized induction on a local cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open MeasureTheory Measure Filter Set _root_.Topology
open Aubert.General ClosedSemidirect
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

private theorem kpLevi_modularCharacter_eq_one :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    letI := (kpParabolicTriple σ D hn B).closed_M.locallyCompactSpace
    ∀ x : (kpParabolicTriple σ D hn B).M, modularCharacter x = 1 := by
  obtain ⟨J, rfl⟩ := (BlockShape.leviRootSubsetEquiv r).symm.surjective B
  exact kpLevi_modularCharacter σ D hn J

/-- The lifted radical of a covered standard parabolic is a limit of compact subgroups. -/
theorem isLimitOfCompactSubgroups_kpRadical :
    letI := D.topology
    Jacquet.Localization.IsLimitOfCompactSubgroups (kpParabolicTriple σ D hn B).U := by
  obtain ⟨J, rfl⟩ := (BlockShape.leviRootSubsetEquiv r).symm.surjective B
  exact isLimitOfCompactSubgroups_kpStandardUnipotent σ D hn J

/-- The modular character of the actual covered parabolic is the modulus of
conjugation on its lifted radical. -/
theorem kpParabolic_modularCharacter_eq :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    let T := kpParabolicTriple σ D hn B
    let d := T.isSemidirectDecomposition
    letI := T.closed_P.locallyCompactSpace
    ∀ x : T.P, modularCharacter x =
      (HaarModulus.closedRestrictCharacter T.U T.closed_U T.P d.le_normalizer x : ℝ≥0) := by
  let := D.topology
  let := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn B
  let d := T.isSemidirectDecomposition
  let : LocallyCompactSpace T.P := T.closed_P.locallyCompactSpace
  let : LocallyCompactSpace T.M := T.closed_M.locallyCompactSpace
  let : LocallyCompactSpace T.U := T.closed_U.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : SecondCountableTopology (GeneralLinear r F) := LocalFieldTopology.generalLinear_secondCountableTopology F r
  let : Finite (projection σ).ker := finite_ker_projection σ hn
  let : SecondCountableTopology σ.Extension := D.secondCountableTopology (projection_surjective σ)
  have hprojection : Continuous d.projection := by
    rw [T.isSemidirectDecomposition_projection d]
    exact continuous_kpParabolicTriple_projection σ D hn B
  have hU := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (isLimitOfCompactSubgroups_kpRadical σ D hn B)
  exact d.modularCharacter_eq_restrictCharacter_of_unimodular hprojection
    (kpLevi_modularCharacter_eq_one σ D hn B) hU

/-- The positive form on normalized induction of unitary genuine Levi data on the cover. -/
def kpNormalizedInductionPositiveForm :
    letI := D.topology
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (A : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B),
      InvariantPositiveForm A.obj.representation →
        InvariantPositiveForm (((kpNormalizedInduction σ D hn ε B).obj A).obj.representation) := by
  letI := D.topology
  letI := D.isTopologicalGroup
  letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  letI : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  letI : T2Space σ.Extension := D.t2Space
  letI : MeasurableSpace σ.Extension := borel σ.Extension
  letI : BorelSpace σ.Extension := ⟨rfl⟩
  intro ε A b
  let T := kpParabolicTriple σ D hn B
  let d := T.isSemidirectDecomposition
  letI : LocallyCompactSpace T.P := T.closed_P.locallyCompactSpace
  letI : LocallyCompactSpace T.M := T.closed_M.locallyCompactSpace
  letI : LocallyCompactSpace T.U := T.closed_U.locallyCompactSpace
  letI : CompactSpace (Induction.LeftQuotient T.P) := kpParabolic_compactSpace σ D hn B
  have hU := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (isLimitOfCompactSubgroups_kpRadical σ D hn B)
  let form := compactQuotientNormalizedInductionForm d T.closed_U T.closed_P
    (kpCover_modularCharacter σ D hn) (kpParabolic_modularCharacter_eq σ D hn B) A.obj b
  let e := (trivialRadicalCharacter T).normalizedInductionIso d rfl hU A.obj
  exact form.ofEquiv (SmoothRep.equivOfIso e)

end Langlands.KazhdanPatterson
