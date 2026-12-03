import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.GenuineContragredient
import Langlands.AllField.Representation.Parabolic.QuotientCompactProof
import Langlands.Analysis.Local.ProductModularCharacter
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular
import Langlands.Representation.Aubert.General.RationalInductionDualityAssembly
import Langlands.Representation.Aubert.General.SemidirectModularCharacter
import Langlands.Representation.Induction.ClosedSemidirectDecomposition
import Langlands.Covering.KazhdanPatterson.CoverModularCharacter

/-! # Smooth duality for normalized induction on a covered general linear group -/

noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal

namespace Langlands.KazhdanPatterson

private theorem LocalSplitData.secondCountableTopology_of_sigmaCompact
    {E G : Type*} [Group E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G]
    {q : E →* G} (D : LocalSplitData q) :
    letI : TopologicalSpace E := D.topology
    SigmaCompactSpace E → SecondCountableTopology E := by
  let _ : TopologicalSpace E := D.topology
  let _ : IsTopologicalGroup E := D.isTopologicalGroup
  let _ : SecondCountableTopology D.base :=
    inferInstanceAs (SecondCountableTopology (D.base : Set G))
  intro hσ
  let f (x : E) (y : D.base) := x * D.lift y
  have hf (x : E) : IsOpenEmbedding (f x) :=
    (Homeomorph.mulLeft x).isOpenEmbedding.comp D.isOpenEmbedding_lift
  obtain ⟨s, hs, hcov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => Set.range (f x)) (fun x => (hf x).isOpen_range) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, ⟨1, by simp [f]⟩⟩)
  have : Countable s := hs.to_subtype
  have : ∀ i : s, SecondCountableTopology (Set.range (f i.val)) := fun i =>
    (hf i.val).isEmbedding.toHomeomorph.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : s => Set.range (f i.val)) (fun i => (hf i.val).isOpen_range)
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x))
  obtain ⟨h, hx⟩ := Set.mem_iUnion.mp hi
  exact Set.mem_iUnion.mpr ⟨⟨i, h⟩, hx⟩

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open GeneralLinear (BlockShape)
open ClosedSemidirect (Triple trivialRadicalCharacter)
open Aubert.General

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

private theorem kpParabolic_isUnimodularModulus (B : BlockShape r) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    let T := kpParabolicTriple σ D hn B
    IsUnimodularModulus T.U T.closed_U := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  obtain ⟨J, rfl⟩ := (BlockShape.leviRootSubsetEquiv r).symm.surjective B
  exact isUnimodularModulus_of_isLimitOfCompactSubgroups _ _
    (isLimitOfCompactSubgroups_kpStandardUnipotent σ D hn J)

/-- Normalized induction of an admissible genuine Levi representation is admissible. -/
theorem kpNormalizedInduction_isAdmissible
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
    (τ : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B) :
    letI : TopologicalSpace σ.Extension := D.topology
    τ.obj.IsAdmissible → ((kpNormalizedInduction σ D hn ε B).obj τ).obj.IsAdmissible := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro hτ
  let T := kpParabolicTriple σ D hn B
  let d := T.isSemidirectDecomposition
  have : CompactSpace (Induction.LeftQuotient T.P) := kpParabolic_compactSpace σ D hn B
  have hproj : Continuous d.projection := by
    rw [T.isSemidirectDecomposition_projection d]
    exact continuous_kpParabolicTriple_projection σ D hn B
  let e := (trivialRadicalCharacter T).normalizedInductionIso d rfl
    (kpParabolic_isUnimodularModulus σ D hn B) τ.obj
  exact isAdmissible_of_equiv (SmoothRep.equivOfIso e).symm
    (normalizedInductionFunctor_obj_isAdmissible d T.closed_U hproj τ.obj hτ)

/-- Smooth duality commutes with the actual same-parabolic normalized induction of
an admissible genuine Levi representation. -/
def kpNormalizedInductionContragredientIso
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
    (τ : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    τ.obj.IsAdmissible → (((kpNormalizedInduction σ D hn ε B).obj τ).contragredient ≅
      (kpNormalizedInduction σ D hn ε.inverse B).obj τ.contragredient) := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  letI : T2Space σ.Extension := D.t2Space
  letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  letI : SecondCountableTopology (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F r
  letI : SecondCountableTopology σ.Extension :=
    D.secondCountableTopology_of_sigmaCompact (sigmaCompactSpace_extension σ D hn)
  borelize σ.Extension
  intro hτ
  apply Classical.choice
  obtain ⟨J, rfl⟩ := (BlockShape.leviRootSubsetEquiv r).symm.surjective B
  let T := kpParabolicTriple σ D hn (kpRootShape r J)
  let d := T.isSemidirectDecomposition
  have hproj : Continuous d.projection := by
    rw [T.isSemidirectDecomposition_projection d]
    exact continuous_kpParabolicTriple_projection σ D hn (kpRootShape r J)
  have : LocallyCompactSpace T.P := T.closed_P.locallyCompactSpace
  have : LocallyCompactSpace T.M := T.closed_M.locallyCompactSpace
  have : LocallyCompactSpace T.U := T.closed_U.locallyCompactSpace
  have : CompactSpace (Induction.LeftQuotient T.P) :=
    kpParabolic_compactSpace σ D hn (kpRootShape r J)
  have hδU : IsUnimodularModulus T.U T.closed_U :=
    kpParabolic_isUnimodularModulus σ D hn (kpRootShape r J)
  have hM : ∀ m : T.M, modularCharacter m = 1 := kpLevi_modularCharacter σ D hn J
  have hδ (q : T.P) : modularCharacter q =
      (HaarModulus.closedRestrictCharacter T.U T.closed_U T.P d.le_normalizer q : ℝ≥0) := by
    simpa only [HaarModulus.closedRestrictCharacter_eq] using
      d.modularCharacter_eq_restrictCharacter_of_unimodular hproj hM hδU q
  let E := Classical.choose (exists_natural_of_compactSpace d T.closed_U T.closed_P hproj
    (kpCover_modularCharacter σ D hn) hδ)
  let χ := trivialRadicalCharacter T
  exact ⟨ObjectProperty.isoMk _
    (SmoothRep.contragredientIso (χ.normalizedInductionIso d rfl hδU τ.obj).symm ≪≫
      E τ.obj hτ ≪≫ (χ.normalizedInductionIso d rfl hδU τ.obj.contragredient).symm)⟩

end Langlands.KazhdanPatterson
