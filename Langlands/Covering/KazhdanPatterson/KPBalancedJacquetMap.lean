import Langlands.Covering.KazhdanPatterson.KPBalancedWeyl
import Langlands.Covering.KazhdanPatterson.CoverNormalizedInductionUnitarity
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSplittingProof
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Category.FiniteIndexRestriction

/-! # The Jacquet intertwiner to the opposite balanced parameter -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Shahidi Aubert.General ClosedSemidirect CategoryTheory Representation
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (hr : 0 < r)
  (σ : CentralTwoCocycle (GeneralLinear (r + r) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => (twoBlocks r r hr hr)
local notation "χ" s:max => (coveredLeviBlockRealPowerCharacter B σ (kpBalancedExponents hr s))
local notation "Q" ε:max s:max => (coveredLeviBlockRealPowerTwist B σ D ε (kpBalancedExponents hr s))

private theorem quotient_of_cuspidal_subquotient_of_shape
    (C : BlockShape (r + r)) (S : Finset (Fin (r + r - 1)))
    (hS : kpRootShape (r + r) S = C) :
    letI := D.topology
    ∀ X A : SmoothRep.{0, u, u} ℂ (leviPreimage C σ),
      X.HasFiniteLength → A.IsIrreducible →
      IsKPLeviQuasicuspidal σ D hn C A.representation →
      SmoothRep.IsSubquotient A X → ∃ f : X ⟶ A, Function.Surjective (SmoothRep.hom f) := by
  subst C
  intro X A hX hA hQ hsub
  exact (kpLeviCuspidalSplitting F (r + r) n σ D hn).2 S X A hX hA
    (isKPStandardCuspidal_of_isKPLeviQuasicuspidal σ D hn S A hQ) hsub

set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
/-- The cuspidal Weyl subquotient is a quotient of the finite-length Jacquet
module. First adjointness gives an actual nonzero map to the opposite balanced
member. -/
theorem exists_kpBalancedInductionMap_of_cuspidal (s : ℝ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B), A.obj.IsIrreducible →
      Nonempty ((kpEqualBlockWeylConjugate σ D hn hr).obj A.obj ≅ A.obj) →
      (∀ t : ℝ, IsKPLeviQuasicuspidal σ D hn B ((Q ε t).obj A).obj.representation) →
      let I := kpNormalizedInduction σ D hn ε B
      let X := (I.obj ((Q ε s).obj A)).obj
      let Y := (I.obj ((Q ε (-s)).obj A)).obj
      ∃ (f : X.representation.IntertwiningMap Y.representation) (v : X), f v ≠ 0 := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : LocallyCompactSpace (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  letI : NonarchimedeanGroup (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro ε A hi hW₀ hQ
  let T := kpParabolicTriple σ D hn B
  let d := T.isSemidirectDecomposition
  let θ := trivialRadicalCharacter T
  let Aₛ := ((Q ε s).obj A).obj
  let Aₜ := ((Q ε (-s)).obj A).obj
  have hAₛ : Aₛ.IsIrreducible := (SmoothRep.isIrreducible_twist_iff (χ s)
    (isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D (kpBalancedExponents hr s)) A.obj).mpr hi
  have hAₜ : Aₜ.IsIrreducible := (SmoothRep.isIrreducible_twist_iff (χ (-s))
    (isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D (kpBalancedExponents hr (-s))) A.obj).mpr hi
  have hU := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (isLimitOfCompactSubgroups_kpRadical σ D hn B)
  let I := normalizedInductionFunctor d T.closed_U
  let J := jacquetFunctor d T.closed_U
  let eₛ : θ.normalizedInductionFunctor.obj Aₛ ≅ I.obj Aₛ := θ.normalizedInductionIso d rfl hU Aₛ
  let eₜ : θ.normalizedInductionFunctor.obj Aₜ ≅ I.obj Aₜ := θ.normalizedInductionIso d rfl hU Aₜ
  let eJ : θ.normalizedLocalizationFunctor.obj (θ.normalizedInductionFunctor.obj Aₛ) ≅ J.obj (I.obj Aₛ) :=
    θ.normalizedLocalizationFunctor.mapIso eₛ
  obtain ⟨hl, hsub⟩ := kpEqualBlockCuspidalJacquet_length_and_subquotient σ D hn hr kpLeviCuspidalGeometricLemma Aₛ hAₛ (hQ s)
  have hl' : repLength (J.obj (I.obj Aₛ)).representation ≤ 2 := by
    rw [← repLength_congr (SmoothRep.equivOfIso eJ)]
    exact hl
  let eW := kpBalancedWeylIso hr σ D hn ε A hW₀.some s
  have hsub' := (SmoothRep.IsSubquotient.of_iso_left eW hsub).of_iso_right eJ
  let S := BlockShape.leviRootSubsetEquiv (r + r) B
  have hS : kpRootShape (r + r) S = B := kpRootShape_leviRootSubsetEquiv _ B
  have hfin : (J.obj (I.obj Aₛ)).HasFiniteLength := by
    apply Module.length_ne_top_iff.mp
    change repLength (J.obj (I.obj Aₛ)).representation ≠ ⊤
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hl'
  obtain ⟨p, hp⟩ := quotient_of_cuspidal_subquotient_of_shape σ D hn B S hS
    (J.obj (I.obj Aₛ)) Aₜ hfin hAₜ (hQ (-s)) hsub'
  let g := SmoothRep.hom p
  have ⟨t, ht⟩ := FiniteIndexRestriction.exists_ne_zero Aₜ.representation hAₜ
  have hg' : g ≠ 0 := by
    obtain ⟨y, hy⟩ := hp t
    intro he
    apply ht
    change g y = t at hy
    rw [he] at hy
    exact hy.symm
  let adj := FirstAdjointness.equiv d T.closed_U hU (I.obj Aₛ) Aₜ
  let f := adj.symm g
  have hf : f ≠ 0 := by
    intro h
    apply hg'
    exact adj.symm.injective (h.trans (map_zero adj.symm).symm)
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    apply hf
    ext v
    exact h v
  let Eₛ := SmoothRep.equivOfIso eₛ
  let Eₜ := SmoothRep.equivOfIso eₜ
  refine ⟨Eₜ.symm.toIntertwiningMap.comp (f.comp Eₛ.toIntertwiningMap), Eₛ.symm v, ?_⟩
  change Eₜ.symm (f (Eₛ (Eₛ.symm v))) ≠ 0
  rw [Representation.Equiv.apply_symm_apply]
  exact fun h => hv (Eₜ.symm.toLinearEquiv.injective (h.trans (map_zero Eₜ.symm.toLinearEquiv).symm))

end Langlands.KazhdanPatterson
