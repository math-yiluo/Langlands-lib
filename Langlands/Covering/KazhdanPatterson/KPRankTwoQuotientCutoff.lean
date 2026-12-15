import Langlands.Covering.KazhdanPatterson.KPRankTwoHeightTruncation
import Langlands.Global.ArthurTruncationLocalBoundedness
import Langlands.Global.AdelicCharacteristicRegionCompact
import Langlands.Global.AdelicSiegelCoveringTruncationData
import Langlands.Global.LeftCosetUnfoldingBound

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.Global.ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "H" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "Δ" => simpleRelativeRoots i ν
local notation "S" => simpleFinset ν hG hi
local notation "H₀" => height hi hK hρ
open Filter

variable (α : characterLattice T) (Y : V T)
local notation "E" => RealTorusSpace.eval T α
variable (hα : simpleRelativeRoots i ν = {α}) (hY : 0 < RealTorusSpace.eval T α Y)
open scoped TensorProduct
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "H₁" => normOneSubgroup F G
local notation "A" => HeightCutoff hi hK hρ α Y

/-- The rational height cutoff on the norm-one quotient. -/
def quotientCutoff (R : ℝ) : Set Q := {q | (q.out : H) ∈ A R}
local notation "Z" => quotientCutoff hi hK hρ α Y

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
theorem mem_quotientCutoff (R : ℝ) (x : H₁) : LeftCosetSpace.mk Γ₁ x ∈ Z R ↔ (x : H) ∈ A R := by
  obtain ⟨_, ⟨r, rfl⟩, he⟩ := LeftCosetSpace.exists_out_mk_eq_mul Γ₁ x
  change (((LeftCosetSpace.mk Γ₁ x).out : H₁) : H) ∈ A R ↔ _
  rw [he, Subgroup.coe_mul, rationalNormOne_val]
  have hr : rational F G r ∈ Γ := ⟨r, rfl⟩
  constructor
  · intro hx δ hδ
    have h := hx _ ((Γ).mul_mem hδ ((Γ).inv_mem hr))
    rwa [mul_assoc, inv_mul_cancel_left] at h
  · intro hx δ hδ
    rw [← mul_assoc]
    exact hx _ ((Γ).mul_mem hδ hr)

variable [IsAffine G.X.left]

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
theorem isClosed_quotientCutoff (R : ℝ) : IsClosed (Z R) := by
  apply (LeftCosetSpace.isQuotientMap_mk Γ₁).isCoinducing.isClosed_preimage.mp
  have he : LeftCosetSpace.mk Γ₁ ⁻¹' Z R = ⋂ δ ∈ Γ, {x : H₁ | E (H₀ (δ * x.val)) ≤ R * E Y} := by
    ext x
    simp only [mem_preimage, mem_quotientCutoff hi hK hρ α Y, HeightCutoff, mem_ofPred_eq, mem_iInter]
  rw [he]
  apply isClosed_iInter; intro δ; apply isClosed_iInter; intro _
  have hc : Continuous fun g : H => E (H₀ g) := by
    simp only [eval_eq_pair]
    exact Idempotence.continuous_pair_height hi hK hρ _
  exact isClosed_le (hc.comp (continuous_const.mul continuous_subtype_val)) continuous_const

include hG hν D hα hY in
/-- Compactness follows by fitting the height bound inside a characteristic region. -/
theorem isCompact_quotientCutoff (R : ℝ) : IsCompact (Z R) := by
  obtain ⟨C, T₀, hC, hrat, hcov⟩ := exists_siegelCovering_rationalCovering hG hi hK hρ hν
  refine (characteristicRegion_compact hG hi D hK hρ hν C hC hrat T₀ (R • Y)).of_isClosed_subset
    (isClosed_quotientCutoff hi hK hρ α Y R) ?_
  intro q hq
  obtain ⟨Tp, x, hx, rfl⟩ := characteristicRegion_covering_of_siegelCovering hG hi D hK hρ hν hC hcov q
  have hh := (mem_quotientCutoff hi hK hρ α Y R x).mp hq 1 (Γ).one_mem
  rw [one_mul] at hh
  refine ⟨x, ?_, rfl⟩
  change x.val ∈ characteristicProduct hG hi D hK hρ C T₀ Tp at hx
  obtain ⟨_, hnm, k, hk, hprod⟩ := Set.mem_mul.mp hx
  obtain ⟨_, ⟨n, hn, rfl⟩, z, hz, rfl⟩ := Set.mem_mul.mp hnm
  obtain ⟨m, hm, hz', hspan, hch⟩ := hz
  have hN := RepresentationGrowth.isUnipotent_standardUnipotentScheme F G T i ν hG hi hν ∅ (Set.empty_subset _)
  have he : H₀ x.val = H₀ z := by
    rw [← hprod, height, hK.height_mul_right _ hk, ← Standard.unipotentToParabolic_comp,
      map_comp_apply_of_hom, hK.height_unipotent_mul hN]
    rfl
  rw [he] at hh
  refine Set.mem_mul.mpr ⟨_, Set.mem_mul.mpr ⟨_, ⟨n, hn, rfl⟩, z, ⟨m, hm, hz', hspan, ?_⟩, rfl⟩, k, hk, hprod⟩
  intro β hβ
  refine ⟨(hch β hβ).1, ?_⟩
  have hβ' := (mem_simpleFinset hG hi).mp hβ
  rw [hα, Set.mem_singleton_iff] at hβ'
  subst β
  rw [coe_simpleFinset hG hi, ← not_lt, weight_pos_iff_root_pos hG hi hν D α Y hα hY,
    map_sub, map_smul, smul_eq_mul, sub_pos]
  exact not_lt.mpr hh

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
include hα hY in
theorem eventually_mem_quotientCutoff {c : ℝ} (hc : CommonCuspHeight hi hK hρ c) (q : Q) :
    ∀ᶠ R in atTop, q ∈ Z R := by
  obtain ⟨r, _, hr⟩ := hc q.out
  filter_upwards [eventually_ge_atTop (max c (E (H₀ (r * q.out))) / E Y)] with R hR
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp ((div_le_iff₀ hY).mp hR)
  intro δ hδ
  by_cases h : c < E (H₀ (δ * q.out))
  · rw [hr δ hδ (by simpa [hα] using h)]
    exact h₂
  · exact (le_of_not_gt h).trans h₁

end Langlands.KazhdanPatterson.RankTwoMoments
