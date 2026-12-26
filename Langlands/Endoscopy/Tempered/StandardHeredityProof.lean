import Langlands.Endoscopy.Tempered.StandardHeredityStatement
import Langlands.Endoscopy.Tempered.RationalHeredityProof
import Langlands.GroupScheme.Rational.DynamicRootOrderedProductProof
import Langlands.GroupScheme.Rational.StandardRootSubsetGeneration
import Langlands.GroupScheme.Rational.RelativeWeylCoxeterProof
import Langlands.GroupScheme.Rational.MinimalStandardDynamicComparison
import Langlands.GroupScheme.Rational.StandardLeviCentralizerRealization
import Langlands.GroupScheme.Rational.CocharacterCentralizerPointDetection
import Langlands.GroupScheme.Rational.StandardAssociatedOppositeTransportReduction

/-! # Whittaker heredity on the standard Levi unipotent -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining.RationalWeyl Plancherel.DynamicOppositeStandardIntertwining

universe u

namespace RationalHeredity

section Projection

variable {H : Type u} [Group H] {P M N : Subgroup H}
    (d : Aubert.General.IsSemidirectDecomposition P M N) (B : Subgroup M)

private def preimageInGroup : Subgroup H := (B.comap d.projection).map P.subtype

private theorem levi_mem_preimage (m : M) :
    m.val ∈ preimageInGroup d B ↔ m ∈ B := by
  constructor
  · rintro ⟨p, hp, he⟩
    have e : p = ⟨m.val, d.levi_le m.property⟩ := Subtype.ext he
    change d.projection p ∈ B at hp
    rwa [e, d.projection_levi] at hp
  · intro h
    refine ⟨⟨m.val, d.levi_le m.property⟩, ?_, rfl⟩
    exact Subgroup.mem_comap.mpr ((d.projection_levi m).symm ▸ h)

private theorem radical_le_preimage : N ≤ preimageInGroup d B := by
  intro x hx
  refine ⟨⟨x, d.unipotent_le hx⟩, ?_, rfl⟩
  apply Subgroup.mem_comap.mpr
  rw [(d.projection_eq_one_iff _).mpr hx]
  exact B.one_mem

end Projection

section Roots

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
    (ν ζ : cocharacterLattice T) (hν : IsGenericCocharacter i ν)

local notation:max "Y" ρ:max => (CommGroupScheme.groupHom ρ ≫ i)
local notation "pt" => (Over.mk (𝟙 (Spec (CommRingCat.of k))))

include hG hi

open RelativeRoot in
private theorem radical_le_of_roots (Q : Subgroup (RationalPoint k G.X))
    (hroot : ∀ a ∈ indivisiblePositiveRoots i ν, (subgroup i a).carrier pt ≤ Q) :
    radical (Y ν) ≤ Q := by
  classical
  let _ := hG.smooth
  obtain ⟨n, a, hinj, ha⟩ := exists_fin_enumeration_indivisiblePositiveRoots i ν
    (hi.isSplitSubtorus.1.finite_relativeRoots i)
  obtain ⟨U, jU, H, j, e, hjU, _, _, _, _, _, hj, he⟩ :=
    dynamicRootOrderedProduct k G hG T i hi ν n a hinj ha
  have hfactor (r : Fin n) : (SubgroupFunctor.range (j r)).carrier pt ≤ Q := by
    rw [(hj r).1.2]
    exact hroot (a r) (ha ▸ Set.mem_range_self r)
  have hle := range_le_of_orderedProductIso j jU e he pt Q hfactor
  rw [hjU.2] at hle
  exact hle

private theorem eq_of_rootAgreement {J : Set (characterLattice T)}
    (hζ : IsStandardCocharacter i ν J ζ)
    (ψ φ : standardPart i ν ζ →* ℂˣ) (h : RootAgreement i ν ζ ψ φ) : ψ = φ := by
  let V := standardPart i ν ζ
  let B := (ψ.eqLocus φ).map V.subtype
  let d := decomposition (Y ζ)
  have hU : radical (Y ν) ≤ preimageInGroup d B := by
    apply radical_le_of_roots hG i hi ν
    intro a ha
    by_cases hzero : latticePairing T a ζ = 0
    · intro x hx
      have hxM : x ∈ levi (Y ζ) :=
        RelativeRoot.subgroup_le_dynamicCentralizer_of_pairing_eq_zero i a ζ hzero pt hx
      have hxU : x ∈ radical (Y ν) := RelativeRoot.subgroup_le_dynamicUnipotent i ν ha.2 pt hx
      let m : levi (Y ζ) := ⟨x, hxM⟩
      exact (levi_mem_preimage d B m).2 ⟨⟨m, hxU⟩, h a ha hzero ⟨m, hxU⟩ hx, rfl⟩
    · have hp := lt_of_le_of_ne (hζ.pairing_nonneg_of_positive i ν ⟨ha.1.1, ha.2⟩) (Ne.symm hzero)
      exact (RelativeRoot.subgroup_le_dynamicUnipotent i ζ hp pt).trans (radical_le_preimage d B)
  apply MonoidHom.ext
  intro x
  have hx : x.val ∈ B := (levi_mem_preimage d B x.val).1 (hU x.property)
  obtain ⟨y, hy, he⟩ := hx
  have : y = x := Subtype.ext he
  exact this ▸ hy

variable [Mono i.hom.hom.left]
include hν

open Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing in
private theorem exists_aligned (hζ : Dominant i ν ζ) : ∃ w, Aligned i ν ζ w := by
  classical
  obtain ⟨hW, hS, A, cs, h⟩ := relativeWeylCoxeter k G hG T i hi ν hν
  let _ := Fintype.ofFinite (relativeWeylGroup i)
  let _ := Fintype.ofFinite (SimpleRoot i ν)
  let J := Finset.univ.filter (fun a : SimpleRoot i ν => latticePairing T a.val ζ = 0)
  have hJ : IsStandardCocharacter i ν (rootSet i ν J) ζ := by
    refine ⟨rootSet_subset i ν J, fun a ha => ?_, fun a ha hnot => ?_⟩
    · let b : SimpleRoot i ν := ⟨a, rootSet_subset i ν J ha⟩
      exact (Finset.mem_filter.mp ((val_mem_rootSet i ν J b).mp ha)).2
    · apply lt_of_le_of_ne (hζ a ha)
      intro he
      exact hnot ((val_mem_rootSet i ν J ⟨a, ha⟩).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩))
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (longestRep cs J)
  have h₀ := isStandardCocharacter_associatedOppositeCocharacter i ν cs hν
    (relativeRootNegation k G hG T i hi) h J w hw hJ
  exact ⟨w, _, _, h₀, hJ, (weylAction_image_associatedStandardFamily i ν cs h J w hw ∅).2⟩

private theorem standardPart_eq (w : normalizerPoints i) (hw : Aligned i ν ζ w) :
    standardPart i ν ζ = part (levi (Y ζ)) (radical (Y ν)) w.val := by
  let _ := hG.smooth
  let _ : ConnectedSpace G.X.left := hG.connectedSpace
  obtain ⟨J₀, J₁, h₀, h₁, he⟩ := hw
  have hfinite := hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν
  have hM := standardLevi_eq_dynamicCentralizer_of_standard dynamicConnected
    hi.isSplitSubtorus.1 i ν hν (relativeRootNegation k G hG T i hi) h₁
  apply Subgroup.ext
  intro m
  have hm : m.val ∈ (standardLevi i ν J₁).carrier pt := by
    rw [hM]
    exact m.property
  have heq := (mem_standardParabolic_unipotent_inv_conj_iff_of_character_images i ν hfinite
    (Set.empty_subset J₀) (Set.empty_subset J₁) ⟨_, h₀⟩ ⟨_, h₁⟩ w (Set.image_empty _) he
    pt m.val hm).2
  rw [standardUnipotent_empty_eq_dynamic i ν hG hi, constantPoint_self] at heq
  change m.val ∈ radical (Y ν) ↔ w.val⁻¹ * m.val * (w.val⁻¹)⁻¹ ∈ radical (Y ν)
  rw [inv_inv]
  exact heq

end Roots

end RationalHeredity

open RationalHeredity

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem standardHeredity : StandardHeredityStatement.{u} := by
  intro k _ _ _ _ G hG T i hi ν ζ
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let _ := hi.isSplitSubtorus.mono
  dsimp only
  intro hν hζ
  have hex := exists_aligned hG i hi ν ζ hν hζ
  refine ⟨hex, ?_, ?_⟩
  · obtain ⟨_, _, _, _, h₁, _⟩ := hex
    exact eq_of_rootAgreement hG i hi ν ζ h₁
  intro w hw
  rw [standardPart_eq hG i hi ν ζ hν w hw]
  obtain ⟨_, _, h₀, _, _⟩ := hw
  refine ⟨back _ _ w.val, fun x => ?_, rationalHeredity k G hG T i hi ν ζ w hν hζ ?_⟩
  · change w.val⁻¹ * x.val.val * (w.val⁻¹)⁻¹ = _
    rw [inv_inv]
  · exact fun a ha => h₀.pairing_nonneg_of_positive i ν ha.1

end Langlands.Endoscopy.Tempered
