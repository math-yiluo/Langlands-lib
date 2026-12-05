import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelAdjunctionStatement
import Langlands.Covering.KazhdanPatterson.KPJacquetAdmissibilityStatement
import Langlands.Covering.KazhdanPatterson.KPJacquetAdmissibilityProof
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Covering.KazhdanPatterson.TorusPreimageHeisenberg
import Langlands.Representation.Aubert.General.NormalizedFrobenius
import Langlands.Representation.Induction.ClosedSemidirectDecomposition
import Langlands.Representation.Smooth.CentralFiniteIndexOccurrence

/-! # Borel Jacquet detection of morphisms to a genuine principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (trivialRadicalCharacter)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kazhdan–Patterson, Lemma I.2.7, from admissibility of the normalized Jacquet modules of the
cover. -/
theorem kpPrincipalBorelAdjunction_of_jacquetAdmissibility
    (hJac : KPJacquetAdmissibilityStatement.{u, u}) : KPPrincipalBorelAdjunctionStatement.{u} := by
  intro F _ _ _ _ r n σ D hn ε P
  dsimp only
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro W hW
  let T := kpParabolicTriple σ D hn (BlockShape.singletons r)
  let J := (trivialRadicalCharacter T).normalizedLocalizationFunctor.obj W
  have hJ : J.IsAdmissible := hJac F r n σ D hn (BlockShape.singletons r) W hW
  let : LocallyCompactSpace T.M := T.closed_M.locallyCompactSpace
  let : NonarchimedeanGroup T.M := subgroupNonarchimedean T.M
  have : Finite (T.M ⧸ Subgroup.center T.M) :=
    finite_quotient_center_leviPreimage_singletons σ hn
  let hΩι := fun a => P.maximal.center_le
    (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)
  let hN := isHeisenbergType_leviPreimage_singletons σ hn
  let hLag := isLagrangian_of_isMaximalCommutative σ P.maximal
  have hθ := injective_comp_inclusion_range_leviCoefficientInclusion σ ε hΩι P.character
    P.coefficient (hN.le_of_isLagrangian hLag)
  let τ : SmoothRep.{0, u, u} ℂ T.M := P.torusRepresentation.obj
  have hτ : τ.IsIrreducible :=
    isIrreducible_smoothInduced_lagrangian hN hLag P.character hθ P.continuous_character
  have hχ (z : Subgroup.center T.M) (v : τ) :
      τ.representation z v = (P.centralCharacter z : ℂ) • v :=
    smoothInduced_lagrangian_apply_of_mem_center hLag P.character z.property v
  change τ.IsSubrepresentation J ↔ _
  rw [CentralFiniteIndex.isSubrepresentation_iff_exists_ne_zero J τ hJ hτ _ hχ]
  let d := T.isSemidirectDecomposition
  have hδ := kpBorelRadical_isUnimodularModulus σ D hn
  let e : (P.principalSeries hn).obj ≅
      (Aubert.General.normalizedInductionFunctor.{u, u} d T.closed_U).obj τ :=
    (trivialRadicalCharacter T).normalizedInductionIso d rfl hδ τ
  let Φ : (W ⟶ (Aubert.General.normalizedInductionFunctor.{u, u} d T.closed_U).obj τ) ≃ₗ[ℂ]
      (J ⟶ τ) :=
    Aubert.General.normalizedFrobeniusEquiv d T.closed_U hδ W τ
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨Φ.symm g ≫ e.inv, fun h => hg ?_⟩
    have h0 : Φ.symm g = 0 := by
      rw [← Category.comp_id (Φ.symm g), ← e.inv_hom_id, ← Category.assoc, h,
        Limits.zero_comp]
    rw [← Φ.apply_symm_apply g, h0, map_zero]
  · rintro ⟨f, hf⟩
    refine ⟨Φ (f ≫ e.hom), fun h => hf ?_⟩
    have h0 : f ≫ e.hom = 0 := (LinearEquiv.map_eq_zero_iff Φ).mp h
    rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, h0, Limits.zero_comp]

/-- Kazhdan–Patterson, Lemma I.2.7: an admissible smooth representation `W` of the cover admits a
nonzero morphism to the genuine principal series exactly when the genuine inducing torus
representation is a subrepresentation of the normalized Borel Jacquet module of `W`. -/
theorem kpPrincipalBorelAdjunction : KPPrincipalBorelAdjunctionStatement.{u} :=
  kpPrincipalBorelAdjunction_of_jacquetAdmissibility kpJacquetAdmissibility.{u, u}

end Langlands.KazhdanPatterson
