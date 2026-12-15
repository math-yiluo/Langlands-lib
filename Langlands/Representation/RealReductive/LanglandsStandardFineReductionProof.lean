import Langlands.Representation.RealReductive.FullLeviRefinement
import Langlands.Representation.RealReductive.LanglandsStandardFineReductionStatement
import Langlands.Representation.RealReductive.CartanFullLeviDiscreteSeries
import Langlands.Representation.RealReductive.LeviConnectedRealPoints
import Langlands.Representation.RealReductive.ZeroReductiveProjection
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs
import Langlands.Representation.RealReductive.InductionBasicProof
import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.HarishChandraParameterExistenceProof
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthProof
import Langlands.Representation.RealReductive.InfinitesimalCharacterFinitenessProof

/-! # Fine realization by induction in stages on the full Levi -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory Langlands.Archimedean
open scoped Langlands.RealReductive
open private isUnitary_of_temperedInducing from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs
open private isAdmissibleGKModule_of_isAdmissibleLC from
  Langlands.Representation.RealReductive.InfinitesimalCharacterFinitenessProof

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace StandardFine

private theorem extend (P : ParabolicPair R) (hL : P.leviGroup.IsInnerType)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (hu : σ.IsUnitary) :
    ∃ π : HilbertRepresentation.{v,w} P.leviSubgroup,
      π.IsUnitary ∧ π.restrictToZeroLevi P = σ := by
  let j := P.leviZeroGroupEquiv.toMonoidHom.comp (P.leviGroup.zeroProjection hL)
  have hj : Continuous j := P.leviZeroGroupEquiv.continuous.comp
    (P.leviGroup.continuous_zeroProjection hL)
  let π : HilbertRepresentation P.leviSubgroup :=
    { Space := σ.Space
      action := σ.action.comp j
      continuous_action := σ.continuous_action.comp ((hj.comp continuous_fst).prodMk continuous_snd) }
  refine ⟨π, fun g => hu (j g), ?_⟩
  have he : (π.restrictToZeroLevi P).action = σ.action := by
    apply MonoidHom.ext
    intro m
    change σ.action (P.leviZeroGroupEquiv (P.leviGroup.zeroProjection hL
      (P.leviZeroGroupEquiv.symm m : P.leviSubgroup))) = σ.action m
    rw [RealReductiveGroup.zeroProjection_zeroGroup, ContinuousMulEquiv.apply_symm_apply]
  unfold HilbertRepresentation.restrictToZeroLevi
  dsimp only [π]
  congr 1

private theorem extend_tempered (P : ParabolicPair R)
    (π : HilbertRepresentation.{v,w} P.leviSubgroup) (hu : π.IsUnitary)
    (hσ : IsIrreducibleTemperedInducingRepresentation P (π.restrictToZeroLevi P)) :
    letI : MeasurableSpace P.leviGroup.zeroGroup := borel _
    letI : BorelSpace P.leviGroup.zeroGroup := ⟨rfl⟩
    π.IsIrreducible ∧ ∃ μ : Measure P.leviGroup.zeroGroup, μ.IsHaarMeasure ∧
      IsTempered P.leviGroup π μ := by
  let : MeasurableSpace P.leviGroup.zeroGroup := borel _
  let : BorelSpace P.leviGroup.zeroGroup := ⟨rfl⟩
  let : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  let : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  refine ⟨⟨hσ.1.1, fun W hW hw => hσ.1.2 W hW (fun m => hw ⟨m, m.property.1⟩)⟩, ?_⟩
  obtain ⟨μ, hμ, ht⟩ := hσ.2
  let e := P.leviZeroSliceEquiv.symm
  refine ⟨μ.map e, e.isHaarMeasure_map μ, fun g => hu g, fun p hp v hv w hw => ?_⟩
  apply e.toHomeomorph.toMeasurableEquiv.memLp_map_measure_iff.mpr
  exact ht.2 p hp v ((P.mem_kFiniteVectors_restrictToZeroLevi_iff π v).mpr hv)
    w ((P.mem_kFiniteVectors_restrictToZeroLevi_iff π w).mpr hw)

private theorem basic_character (hR : R.IsInnerType) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (hb : P.IsBasicData σ ν) :
    ∃ ξ, HasInfinitesimalCharacterOnHarishChandraModule R
      (P.normalizedInduction σ ν).toFrechet ξ := by
  obtain ⟨⟨T, hT⟩, χ, hχ⟩ := basicDataInfinitesimalCharacterData R hR langlandsDecomposition P σ ν hb
  obtain ⟨_, _, _, _, hTC, _, _, _, _, hrest⟩ :=
    inducedInfinitesimalCharacter 𝔸 G R P hR T hT
  obtain ⟨Λ, hΛ⟩ := harishChandraParameterExistence _ _ hTC χ
  obtain ⟨_, ξ, _, _, hξ⟩ := (hrest σ Λ χ hΛ hχ).1 ν
  exact ⟨ξ, hξ⟩

private theorem conclude (hR : R.IsInnerType) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (hd : IsLanglandsData P σ ν) (Q : ParabolicPair R)
    (δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup) (η : Q.ComplexDual)
    (hf : Q.IsFineBasicData δ η)
    (he : (P.normalizedInduction σ ν).IsEquivalent (Q.normalizedInduction δ η)) :
    let X := hilbertGKModule R (P.normalizedInduction σ ν)
    X.IsAdmissible ∧ X.HasFiniteLength ∧ (∃ ξ, X.HasInfinitesimalCharacter ξ) ∧
      X.IsOfHilbertRepresentation (Q.normalizedInduction δ η) := by
  intro X
  obtain ⟨e, he⟩ := he
  obtain ⟨ξ, ρ, d, hHC, hξ⟩ := basic_character hR Q δ η hf.1
  let π := (P.normalizedInduction σ ν).toFrechet
  have hπ := isHarishChandraModuleOf_harishChandra R π
  have heq := isEquivalent_harishChandraModule (π := π)
    (τ := (Q.normalizedInduction δ η).toFrechet) e he hπ hHC
  obtain ⟨E, hK, hE⟩ := heq
  have hX : HasSpecifiedInfinitesimalCharacter R X.lieAction ξ :=
    HasSpecifiedInfinitesimalCharacter.of_injective R E.toLinearMap hE E.injective hξ
  obtain ⟨_, hA⟩ := (inductionBasicStatement 𝔸 G R P hR).2.2 σ
    (isUnitary_of_temperedInducing P σ hd.1) hd.1.1
  have ha : X.IsAdmissible := isAdmissibleGKModule_of_isAdmissibleLC hπ (hA ν).1
  exact ⟨ha, (infinitesimalCharacterFiniteLength 𝔸 G R hR ξ).2 _ _ _ X.compatible ha hX,
    ⟨ξ, hX⟩, ρ, d, hHC, E, hK, hE⟩

end StandardFine

open StandardFine

/-- Apply tempered embedding on the full Levi and refine the induction in stages. -/
theorem langlandsStandardFineReduction (R : RealReductiveGroup 𝔸 G) :
    LanglandsStandardFineReductionStatement.{u,v,w} R := by
  intro hTemp hR P σ ν hd X
  have hL := P.leviGroup_isConnectedRealPoints_of_connectedRealPoints hR
  obtain ⟨π, hu, rfl⟩ := extend P (connectedRealPointsInnerType 𝔸 _ _ hL) σ
    (isUnitary_of_temperedInducing P σ hd.1)
  let : MeasurableSpace P.leviGroup.zeroGroup := borel _
  let : BorelSpace P.leviGroup.zeroGroup := ⟨rfl⟩
  obtain ⟨hi, μ, hμ, ht⟩ := extend_tempered P π hu hd.1
  obtain ⟨Q, δ, η, _, hf, hη, e, he⟩ :=
    (hTemp 𝔸 _ P.leviGroup μ π hL hi ht).1 hu
  obtain ⟨Q', δ', η', _, _, hf', _, _, he'⟩ :=
    P.exists_fineBasicRefinement ν Q δ η hR π hf hη e he
  obtain ⟨ha, hl, hχ, hrep⟩ := conclude (connectedRealPointsInnerType 𝔸 G R hR)
    P _ ν hd Q' δ' η' hf' he'
  exact ⟨ha, hl, hχ, Q', δ', η', hf', hrep⟩

end Langlands.RealReductive
