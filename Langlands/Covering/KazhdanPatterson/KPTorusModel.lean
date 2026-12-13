import Langlands.Covering.KazhdanPatterson.KPGenuineJacquetQuotient
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesCentralCharacterIso
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityReduction
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.Representation.Filtration.CentralEigenspaceSplitting

/-! # Realization of genuine torus representations and principal-series embeddings -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)
open NormalizedTwoCocycle.Extension (projection)
open Subgroup (center)

attribute [local instance] trivialCoefficientAction

/-- The irreducible inducing data give a concrete model for the given torus representation. -/
def IsKPTorusModel {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    (D : LocalSplitData (projection σ)) {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (τ : KPGenuineLeviSmoothRep.{0,0} σ D.topology ε (singletons r))
    (P : KPPrincipalSeriesCharacter σ D ε) : Prop :=
  letI := D.topology
  Nonempty (τ.obj.representation.Equiv P.torusRepresentation.obj.representation)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

include hn in
set_option maxHeartbeats 1300000 in
/-- Stone–von Neumann theory realizes every irreducible genuine smooth torus representation
by a continuous character on a maximal commutative subgroup. -/
theorem exists_kpTorusModel (τ : KPGenuineLeviSmoothRep.{0,0} σ D.topology ε (singletons r))
    (hi : letI := D.topology; τ.obj.IsIrreducible) : ∃ P, IsKPTorusModel D τ P := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_nonarchimedean F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := D.nonarchimedeanGroup
  have := sigmaCompactSpace_extension σ D hn
  let M := leviPreimage (singletons r) σ
  have : LocallyCompactSpace M := (kpParabolicTriple σ D hn (singletons r)).closed_M.locallyCompactSpace
  have : SigmaCompactSpace M := (kpParabolicTriple σ D hn (singletons r)).closed_M.sigmaCompactSpace
  have : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (singletons r) σ)
  obtain ⟨ω, hω⟩ := (Renard.Smooth.centralCharacter.{0,0,0} M (center M) le_rfl).1
    τ.obj τ.obj.representation τ.obj.isSmooth hi
  have : τ.obj.representation.IsIrreducible := hi
  have : Nontrivial τ.obj := CuspidalSupport.nontrivial_of_isIrreducible τ.obj.representation
  obtain ⟨v, hv⟩ := exists_ne (0 : τ.obj)
  have hker : IsOpen (ω.ker : Set (center M)) := by
    obtain ⟨U, hU⟩ := τ.obj.isSmooth v
    apply Subgroup.isOpen_mono (H₁ := U.toSubgroup.comap (center M).subtype)
      _ (U.isOpen.preimage continuous_subtype_val)
    intro z hz
    have hz1 := hU ⟨(z : M), hz⟩
    change τ.obj.representation z v = v at hz1
    rw [hω] at hz1
    apply Units.ext
    apply smul_left_injective ℂ hv
    simpa only [Units.val_one, one_smul] using hz1
  have hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hZ : IsOpen ((center M : Subgroup M) : Set M) := by
    have : (center M).FiniteIndex := hN.isSpecialPair.finiteIndex
    apply (center M).isOpen_of_isClosed_of_finiteIndex
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  obtain ⟨Ω, hΩ⟩ := exists_isLagrangian hN
  have hm := (GroupTheory.isMaximalCommutative_iff_centralizer_eq Ω).mpr hΩ
  obtain ⟨θ, hc, he⟩ := exists_extension_isOpen_ker hm.center_le hm.isMulCommutative hZ ω hker
  have hgen : ∀ a, θ ⟨_, hm.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a)⟩ = ε.val a := by
    intro a
    let z : center M := ⟨_, leviPreimageCoefficientInclusion_mem_center (singletons r) σ a⟩
    refine (DFunLike.congr_fun he z).trans ?_
    apply Units.ext
    apply smul_left_injective ℂ hv
    exact (hω z v).symm.trans (τ.property a v)
  have hθ := injective_comp_inclusion_range_leviCoefficientInclusion σ ε
    (fun a => hm.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a)) θ hgen
    (hN.le_of_isLagrangian hΩ)
  obtain ⟨e⟩ := nonempty_equiv_stoneVonNeumannRepresentation hN hΩ θ hθ τ.obj.representation hi
    (fun z hz x => (hω ⟨z, hz⟩ x).trans (by rw [← he]; rfl))
  exact ⟨⟨Ω, hm, θ, hc, hgen⟩, ⟨e.trans (smoothInducedLagrangianEquiv hN hΩ θ hθ hc).symm⟩⟩

/-- A nonquasicuspidal irreducible genuine representation in rank two embeds in a principal series. -/
theorem exists_rankTwo_principal_embedding
    (G : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (D : LocalSplitData (projection G)) (L : KPGenuineSmoothRep.{0,0} G D.topology ε)
    (hi : letI := D.topology; L.obj.IsIrreducible)
    (hq : letI := D.topology; ¬ IsKPQuasicuspidal G D hn L.obj.representation) :
    letI := D.topology
    ∃ P : KPPrincipalSeriesCharacter G D ε, SmoothRep.IsSubrepresentation L.obj (P.principalSeries hn).obj := by
  let := D.topology
  obtain ⟨τ, hτ⟩ := exists_rankTwo_genuine_torus_quotient hn G D L hi hq
  obtain ⟨P, ⟨e⟩⟩ := exists_kpTorusModel G D hn τ hτ.1
  obtain ⟨hir, q, hs⟩ := hτ
  refine ⟨P, IsKPGenuineInducingQuotient.embedding G D hn (singletons 2) L hi
    (τ := P.torusRepresentation) ?_⟩
  exact ⟨(CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mp hir,
    SmoothRep.ofHom (e.toIntertwiningMap.comp (SmoothRep.hom q)), e.surjective.comp hs⟩

end Langlands.KazhdanPatterson
