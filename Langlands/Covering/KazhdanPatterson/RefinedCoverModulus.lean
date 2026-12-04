import Langlands.Covering.KazhdanPatterson.RefinedCoverRadical
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Covering.KazhdanPatterson.BlockCoverConjugation
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.HarmonicAnalysis.FiniteProductHaarModulus
import Langlands.HarmonicAnalysis.HaarConjugacy
import Langlands.Representation.Aubert.General.SemidirectRestriction

/-! # The normalization of Jacquet restriction in a covered refinement -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement flattenedLeviEquiv flattenedLeviEquiv_embedding
  flattenedLeviProductEquiv haarChar_eq_of_conjugacy)
open HarmonicAnalysis (piAutomorphism haarChar_piAutomorphism)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (IsSemidirectDecomposition)
open HaarModulus
open MeasureTheory
open scoped NNReal

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id _) (B.leviEmbedding F))
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

set_option quotPrecheck false

local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "R" => refinedCoveredRadical B S n hn hA σ
local notation "L" => (leviPreimage (B.flatten S) σ).subgroupOf (leviPreimage B σ)
local notation "p" => coarsePowerProjection B n hA κ H c σ m hB
local notation "T" => kpParabolicTriple σ D hn (B.flatten S)
local notation "Tᵢ" => fun i => kpParabolicTriple (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (S i)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The flattened covered Levi is a subgroup of the coarse covered Levi. -/
theorem leviPreimage_flatten_le :
    leviPreimage (B.flatten S) σ ≤ leviPreimage B σ := by
  rintro x ⟨g, hg⟩
  exact ⟨(flattenedLeviEquiv F B S g).val, (flattenedLeviEquiv_embedding F B S g).trans hg⟩

/-- The covered parabolic of the refinement, viewed in the coarse Levi. -/
theorem refinedCoveredDecomposition :
    letI : TopologicalSpace σ.Extension := D.topology
    IsSemidirectDecomposition ((T).P.subgroupOf (leviPreimage B σ)) L R := by
  let : TopologicalSpace σ.Extension := D.topology
  exact (T).isSemidirectDecomposition.subgroupOf_of_levi_le (leviPreimage_flatten_le B S σ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The lift of a product of inner Levi elements lies in the flattened
covered Levi. -/
theorem blockCoverLift_mem_refinedLevi
    (y : ∀ i, (twistedBlockCocycle B κ H c i).Extension)
    (hy : ∀ i, y i ∈ leviPreimage (S i) (twistedBlockCocycle B κ H c i)) :
    blockCoverLift B κ H c σ m y ∈ L := by
  have h (i : Fin B.length) := hy i
  choose g hg using h
  let g' := (flattenedLeviProductEquiv F B S).symm g
  refine ⟨g', ?_⟩
  change (B.flatten S).leviEmbedding F g' = B.leviEmbedding F (fun i => (y i).right)
  rw [← flattenedLeviEquiv_embedding F B S g']
  apply congrArg (B.leviEmbedding F)
  change (fun i => (S i).leviEmbedding F (flattenedLeviProductEquiv F B S g' i)) = _
  rw [MulEquiv.apply_symm_apply]
  exact funext hg

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The power presentation sends refined Levi factors to the flattened
covered Levi. -/
theorem coarsePowerProjection_mem_refinedLevi
    (y : ∀ i, powerFactorPreimage B n κ H c i)
    (hy : ∀ i, (y i).val ∈ leviPreimage (S i) (twistedBlockCocycle B κ H c i)) :
    p y ∈ L :=
  blockCoverLift_mem_refinedLevi B S σ κ H c m (fun i => (y i).val) hy

set_option maxHeartbeats 850000 in
include hB in
/-- The inverse half-modulus on the relative radical is the product of the
inverse half-moduli on the corresponding covered block radicals. -/
theorem refinedCoveredInverseHalfCharacter_blockCoverLift
    (y : ∀ i, (twistedBlockCocycle B κ H c i).Extension)
    (hy : ∀ i, y i ∈ leviPreimage (S i) (twistedBlockCocycle B κ H c i)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
    letI : LocallyCompactSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    let hclosed : IsClosed (leviPreimage B σ : Set σ.Extension) :=
      (B.isClosed_leviSubgroup F).preimage D.continuous_projection
    letI : LocallyCompactSpace (leviPreimage B σ) := hclosed.locallyCompactSpace
    letI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
    letI : ∀ i, LocallyCompactSpace (twistedBlockCocycle B κ H c i).Extension :=
      fun i => (Dᵢ i).locallyCompactSpace
    closedInverseHalfCharacter R ((T).closed_U.preimage continuous_subtype_val)
        L (refinedCoveredDecomposition B S σ D hn).levi_le_normalizer
        ⟨blockCoverLift B κ H c σ m y, blockCoverLift_mem_refinedLevi B S σ κ H c m y hy⟩ =
      ∏ i, closedInverseHalfCharacter ((Tᵢ) i).U ((Tᵢ) i).closed_U ((Tᵢ) i).M
        ((Tᵢ) i).isSemidirectDecomposition.levi_le_normalizer ⟨y i, hy i⟩ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let hclosed : IsClosed (leviPreimage B σ : Set σ.Extension) :=
    (B.isClosed_leviSubgroup F).preimage D.continuous_projection
  let : LocallyCompactSpace (leviPreimage B σ) := hclosed.locallyCompactSpace
  let : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  let : ∀ i, LocallyCompactSpace (twistedBlockCocycle B κ H c i).Extension :=
    fun i => (Dᵢ i).locallyCompactSpace
  let : ∀ i, IsTopologicalGroup (twistedBlockCocycle B κ H c i).Extension :=
    fun i => (Dᵢ i).isTopologicalGroup
  let : T2Space F := LocalFieldTopology.t2Space F
  let : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let I (i : Fin B.length) := (S i).unipotentSubgroup F
  let hR : IsClosed (R : Set (leviPreimage B σ)) := (T).closed_U.preimage continuous_subtype_val
  let d := refinedCoveredDecomposition B S σ D hn
  let z : L := ⟨blockCoverLift B κ H c σ m y, blockCoverLift_mem_refinedLevi B S σ κ H c m y hy⟩
  let zᵢ (i : Fin B.length) : ((Tᵢ) i).M := ⟨y i, hy i⟩
  let σᵢ (i : Fin B.length) := twistedBlockCocycle B κ H c i
  let γ := normalizerConj R ⟨z.val, d.levi_le_normalizer z.property⟩
  let γᵢ (i : Fin B.length) := normalizerConj ((Tᵢ) i).U
    ⟨(zᵢ i).val, ((Tᵢ) i).isSemidirectDecomposition.levi_le_normalizer (zᵢ i).property⟩
  let a (i : Fin B.length) := normalizerConj (I i)
    ⟨projection (σᵢ i) (zᵢ i).val, (S i).leviSubgroup_le_normalizer_unipotentSubgroup F (hy i)⟩
  let E := refinedCoveredRadicalCoordinates B S n hn hA κ H c σ m hB D Dᵢ
  let Eᵢ (i : Fin B.length) : I i ≃ₜ* ((Tᵢ) i).U :=
    let s := blockRadicalSection n hn hA (S i) (σᵢ i)
    (blockParabolicTriple (S i)).radicalLiftContinuousEquiv (projection (σᵢ i)) s.val s.property
      (Dᵢ i).continuous_projection
      (continuous_blockUnipotentSplitting n hn (Dᵢ i) (projection_surjective (σᵢ i))
        (σᵢ i).ker_projection_le_center ((σᵢ i).ker_projection_pow n hA) (S i))
  let : LocallyCompactSpace R := hR.locallyCompactSpace
  let : ∀ i, LocallyCompactSpace (I i) := fun i => ((S i).isClosed_unipotentSubgroup F).locallyCompactSpace
  let : ∀ i, LocallyCompactSpace ((Tᵢ) i).U := fun i => ((Tᵢ) i).closed_U.locallyCompactSpace
  let : ∀ i, SecondCountableTopology (GeneralLinear (B.size i) F) := fun i =>
    generalLinearGroup_secondCountableTopology F (B.size i)
  let : ∀ i, SecondCountableTopology (I i) := fun i =>
    TopologicalSpace.Subtype.secondCountableTopology (I i : Set (GeneralLinear (B.size i) F))
  let : MeasurableSpace R := borel R
  let : BorelSpace R := ⟨rfl⟩
  let : ∀ i, MeasurableSpace (I i) := fun i => borel (I i)
  let : ∀ i, BorelSpace (I i) := fun i => ⟨rfl⟩
  let : ∀ i, MeasurableSpace ((Tᵢ) i).U := fun i => borel ((Tᵢ) i).U
  let : ∀ i, BorelSpace ((Tᵢ) i).U := fun i => ⟨rfl⟩
  have hz : coveredLeviBlockProjection B σ z.val = fun i => projection (σᵢ i) (y i) := by
    apply B.leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection]
    rfl
  have hrel : mulEquivHaarChar γ = ∏ i, mulEquivHaarChar (a i) := by
    rw [← haarChar_piAutomorphism a]
    apply haarChar_eq_of_conjugacy E
    intro u
    funext i
    apply Subtype.ext
    change coveredLeviBlockProjection B σ (z.val * u.val * z.val⁻¹) i =
      projection (σᵢ i) (y i) * coveredLeviBlockProjection B σ u.val i *
        (projection (σᵢ i) (y i))⁻¹
    rw [map_mul, map_mul, map_inv, hz]
    rfl
  have hinner (i : Fin B.length) : mulEquivHaarChar (a i) = mulEquivHaarChar (γᵢ i) := by
    apply haarChar_eq_of_conjugacy (Eᵢ i)
    intro u
    let s := blockRadicalSection n hn hA (S i) (σᵢ i)
    have hval (w : ((Tᵢ) i).U) :
        ((Eᵢ i).symm w).val = projection (σᵢ i) w.val :=
      (s.property ((Eᵢ i).symm w)).symm.trans
        (congrArg (fun v : ((Tᵢ) i).U => projection (σᵢ i) v.val)
          ((Eᵢ i).apply_symm_apply w))
    apply (Eᵢ i).symm.injective
    rw [ContinuousMulEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [hval]
    change projection (σᵢ i) (zᵢ i).val * u.val * (projection (σᵢ i) (zᵢ i).val)⁻¹ =
      projection (σᵢ i) ((zᵢ i).val * (Eᵢ i u).val * (zᵢ i).val⁻¹)
    rw [map_mul, map_mul, map_inv]
    change _ = _ * projection (σᵢ i) (s.val u) * _
    rw [s.property]
  have hδ : closedRestrictCharacter R hR L d.levi_le_normalizer z =
      ∏ i, closedRestrictCharacter ((Tᵢ) i).U ((Tᵢ) i).closed_U ((Tᵢ) i).M
        ((Tᵢ) i).isSemidirectDecomposition.levi_le_normalizer (zᵢ i) := by
    apply Units.ext
    rw [Units.coe_prod]
    exact hrel.trans (Finset.prod_congr rfl fun i _ => hinner i)
  let l := Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom
  let b := l.comp (Units.map NNReal.sqrtHom.toMonoidHom)
  change (b (closedRestrictCharacter R hR L d.levi_le_normalizer z))⁻¹ =
    ∏ i, (b (closedRestrictCharacter ((Tᵢ) i).U ((Tᵢ) i).closed_U ((Tᵢ) i).M
      ((Tᵢ) i).isSemidirectDecomposition.levi_le_normalizer (zᵢ i)))⁻¹
  rw [hδ, map_prod, Finset.prod_inv_distrib]

end Langlands.KazhdanPatterson
