import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.GenuineContragredient
import Langlands.AllField.Representation.Parabolic.QuotientCompactProof
import Langlands.Analysis.Local.ProductModularCharacter
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular
import Langlands.Representation.Aubert.General.RationalInductionDualityAssembly
import Langlands.Representation.Aubert.General.SemidirectModularCharacter
import Langlands.Representation.Induction.ClosedSemidirectDecomposition

/-! # Smooth duality for normalized induction on a covered general linear group -/

noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal

namespace Langlands.KazhdanPatterson

private theorem modularCharacter_eq_of_proper_surjection
    {E G : Type*} [Group E] [Group G] [TopologicalSpace E] [TopologicalSpace G]
    [IsTopologicalGroup E] [IsTopologicalGroup G] [LocallyCompactSpace E] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    (q : E →* G) (hq : IsProperMap q) (hs : Function.Surjective q) (x : E) :
    modularCharacter x = modularCharacter (q x) := by
  borelize E G
  let ν : Measure G := (haar : Measure E).map q
  have : ν.IsHaarMeasure := Measure.isHaarMeasure_map haar q hq.continuous hs
    (isProperMap_iff_tendsto_cocompact.mp hq).2
  have hmap : ν.map (· * q x) = modularCharacter x • ν := by
    change ((haar : Measure E).map q).map (· * q x) = _
    rw [Measure.map_map (measurable_mul_const _) hq.continuous.measurable,
      show ((· * q x) : G → G) ∘ q = q ∘ (· * x)
        from funext (fun t => (map_mul q t x).symm),
      ← Measure.map_map hq.continuous.measurable (measurable_mul_const x),
      Induction.map_mul_right_haar_eq, Measure.map_smul _ hq.continuous.measurable.aemeasurable]
  change modularCharacter x = modularCharacterFun (q x)
  rw [modularCharacterFun_eq_haarScalarFactor ν]
  rw! [hmap]
  simp [haarScalarFactor_smul]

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

include hn in
/-- The modular character of the whole cover is trivial. -/
theorem kpCover_modularCharacter (x : σ.Extension) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    modularCharacter x = 1 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let _ : SecondCountableTopology (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F r
  exact (modularCharacter_eq_of_proper_surjection (projection σ)
    (isProperMap_projection σ D hn) (projection_surjective σ) x).trans
    (BaseChange.modularCharacterFun_generalLinear F r (projection σ x))

/-- A covered standard Levi is unimodular by the proper block projection to a product of general
linear groups. -/
theorem kpLevi_modularCharacter (J : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : LocallyCompactSpace (kpStandardLevi σ J) :=
      (kpStandardLevi_isClosed σ D hn J).locallyCompactSpace
    ∀ x : kpStandardLevi σ J, modularCharacter x = 1 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : LocallyCompactSpace (kpStandardLevi σ J) :=
    (kpStandardLevi_isClosed σ D hn J).locallyCompactSpace
  intro x
  let B := kpRootShape r J
  let _ : ∀ i : Fin B.length, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  let _ : ∀ i : Fin B.length, T2Space (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_t2Space F (B.size i)
  let _ : ∀ i : Fin B.length, SecondCountableTopology (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_secondCountableTopology F (B.size i)
  let q : kpStandardLevi σ J →* B.Levi F := coveredLeviBlockProjection B σ
  have hq : IsProperMap q := isProperMap_iff_isCompact_preimage.mpr
    ⟨continuous_coveredLeviBlockProjection σ D B, fun _ hC =>
      isCompact_preimage_coveredLeviBlockProjection σ D hn J hC⟩
  rw [modularCharacter_eq_of_proper_surjection q hq (coveredLeviBlockProjection_surjective σ B),
    ProductMeasure.modularCharacter_pi]
  exact Finset.prod_eq_one (fun i _ => BaseChange.modularCharacterFun_generalLinear F
    (B.size i) (q x i))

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
