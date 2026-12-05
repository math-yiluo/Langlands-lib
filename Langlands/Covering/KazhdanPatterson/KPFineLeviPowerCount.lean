import Langlands.Covering.KazhdanPatterson.KPRefinedPowerCoinduction
import Langlands.Representation.Clifford.RestrictionEndomorphismBound

/-! # Endomorphisms of a covered fine Levi representation on the power tuples

Let `B` be a block shape of `r`, `S` a refinement of its blocks and `C = B.flatten S`. Write `L`
for the covered Levi of `C` in the cover `σ` of `GL_r`, `Z` for its ambient center
`coveredLeviAmbientCenter C σ`, `Q` for the power tuples of the product of the covered refined
Levis and `φ = fineLeviPowerMap : Q → L`.

* `CommutatorTwistModel.normal_of_commutator_mem`: a subgroup containing every commutator is normal.
* `Clifford.finiteDimensional_finrank_end_le_one`: if every endomorphism of `ρ` is a scalar,
  the endomorphisms of `ρ` form a space of dimension at most one.
* `mem_sup_range_fineLeviPowerMap`: an element of `L` lying in the covered determinant-power
  subgroup of the covered coarse Levi lies in `Z ⊔ φ(Q)`.
* `index_sup_range_fineLeviPowerMap_le`: `[L : Z ⊔ φ(Q)]` is at most the index of the ambient
  center times the covered determinant-power subgroup in the covered coarse Levi.
* `finiteDimensional_finrank_end_fineLeviPowerMap_le`: if all comparison cochains are trivial
  and `τB` is an irreducible genuine representation of `L` on which `Z` acts through a
  character, the endomorphisms of `τB ∘ φ` form a space of dimension at most `[L : Z ⊔ φ(Q)]`.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uV

variable {G : Type uG} [Group G]

/-- **Schur's lemma in dimension form.** If every endomorphism of `ρ` is a scalar, the
endomorphisms of `ρ` form a finite-dimensional space of dimension at most one. -/
theorem finiteDimensional_finrank_end_le_one {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)
    (h : ∀ f : ρ.IntertwiningMap ρ, ∃ c : ℂ, f = c • IntertwiningMap.id ρ) :
    FiniteDimensional ℂ (ρ.IntertwiningMap ρ) ∧ Module.finrank ℂ (ρ.IntertwiningMap ρ) ≤ 1 := by
  have hs : Function.Surjective (LinearMap.toSpanSingleton ℂ _ (IntertwiningMap.id ρ)) :=
    fun f => (h f).imp fun c hc => hc.symm
  have : FiniteDimensional ℂ (ρ.IntertwiningMap ρ) := Module.Finite.of_surjective _ hs
  exact ⟨this, finrank_le_one (IntertwiningMap.id ρ) fun f => (h f).imp fun c hc => hc.symm⟩

end Langlands.Clifford

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement flattenedLeviProductEquiv flattenedLeviEquiv_embedding)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "C" => B.flatten S
local notation "κ" => fun i => K (B.size i)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "M" => Subgroup.pi Set.univ Mᵢ
local notation "Q" => (blockCoverPowerSubgroup B n κ H c).subgroupOf M

variable (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)

local notation "φQ" => fineLeviPowerMap B S K H c m hB

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every element of the covered fine Levi has the same projection as the lift of a refined Levi
tuple. -/
theorem exists_fineLeviLift_projection_eq (l : leviPreimage C σ) :
    ∃ w : M, projection σ (fineLeviLift B S K H c m w : (σ).Extension) =
      projection σ (l : (σ).Extension) := by
  obtain ⟨g', hg'⟩ := l.property
  let g := flattenedLeviProductEquiv F B S g'
  let w : M := ⟨fun i => sectionMap ((G) (B.size i)) ((S i).leviEmbedding F (g i)),
    fun i _ => ⟨g i, rfl⟩⟩
  refine ⟨w, ?_⟩
  rw [fineLeviLift_apply, ← hg', ← flattenedLeviEquiv_embedding F B S g']
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The lift of a tuple of block elements lies in the covered determinant-power subgroup of the
coarse Levi exactly when every block element lies in its determinant-power preimage. -/
theorem blockCoverLift_mem_coveredLeviPowerSubgroup_iff (w : ∀ i, ((G) (B.size i)).Extension) :
    blockCoverLift B κ H c σ m w ∈ coveredLeviPowerSubgroup B n σ ↔
      w ∈ blockCoverPowerSubgroup B n κ H c := by
  have hproj : coveredLeviBlockProjection B σ (blockCoverLift B κ H c σ m w) =
      fun i => projection ((G) (B.size i)) (w i) :=
    B.leviEmbedding_injective F ((leviEmbedding_coveredLeviBlockProjection B σ _).trans rfl)
  change coveredLeviBlockProjection B σ _ ∈ (blockPowerQuotientMap (F := F) B n).ker ↔ _
  rw [mem_blockPowerQuotientMap_ker_iff, mem_blockCoverPowerSubgroup_iff, hproj]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An element of the covered fine Levi lying in the covered determinant-power subgroup of the
coarse Levi lies in the ambient center times the image of the power tuples. -/
theorem mem_sup_range_fineLeviPowerMap (l : leviPreimage C σ)
    (hl : Subgroup.inclusion (leviPreimage_flatten_le B S σ) l ∈ coveredLeviPowerSubgroup B n σ) :
    l ∈ coveredLeviAmbientCenter C σ ⊔ (φQ).range := by
  obtain ⟨w, hw⟩ := exists_fineLeviLift_projection_eq B S K H c m l
  have hwQ : w.val ∈ blockCoverPowerSubgroup B n κ H c := by
    rw [← blockCoverLift_mem_coveredLeviPowerSubgroup_iff B K H c m,
      mem_coveredLeviPowerSubgroup_iff]
    rw [mem_coveredLeviPowerSubgroup_iff] at hl
    change projection σ ((blockCoverLift B κ H c σ m w.val : leviPreimage B σ) : (σ).Extension) ∈
      (blockPowerEmbedding (F := F) B n).range
    rw [← fineLeviLift_apply, hw]
    exact hl
  have hφ : φQ ⟨w, hwQ⟩ = fineLeviLift B S K H c m w := Subtype.ext rfl
  have hker : ((fineLeviLift B S K H c m w)⁻¹ * l : (σ).Extension) ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker, map_mul, Subgroup.coe_inv, map_inv, hw, inv_mul_cancel]
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hker
  obtain ⟨a, ha⟩ := hker
  have hz : (fineLeviLift B S K H c m w)⁻¹ * l ∈ coveredLeviAmbientCenter C σ := by
    change ((fineLeviLift B S K H c m w)⁻¹ * l : (σ).Extension) ∈ Subgroup.center (σ).Extension
    rw [← ha]
    exact CentralTwoCocycle.inl_mem_center σ a
  rw [← mul_inv_cancel_left (fineLeviLift B S K H c m w) l]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right ⟨⟨w, hwQ⟩, hφ⟩) (Subgroup.mem_sup_left hz)

variable (hn : (n : F) ≠ 0)

include hn in
/-- The index of the ambient center times the image of the power tuples in the covered fine
Levi is at most the index of the ambient center times the covered determinant-power subgroup in
the covered coarse Levi. -/
theorem index_sup_range_fineLeviPowerMap_le :
    (coveredLeviAmbientCenter C σ ⊔ (φQ).range).index ≤
      (coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B n σ).index := by
  let ι := Subgroup.inclusion (leviPreimage_flatten_le B S σ)
  set Kc := coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B n σ with hKc
  have : (coveredLeviPowerSubgroup B n σ).FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B n σ hn
  have : Kc.FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have : Kc.Normal := Subgroup.sup_normal _ _
  have hle : Kc.comap ι ≤ coveredLeviAmbientCenter C σ ⊔ (φQ).range := by
    intro l hl
    obtain ⟨z, hz, x, hx, hzx⟩ := Subgroup.mem_sup_of_normal_right.mp (Subgroup.mem_comap.mp hl)
    let z' : leviPreimage C σ := ⟨z.val, center_le_leviPreimage C σ hz⟩
    have hz' : z' ∈ coveredLeviAmbientCenter C σ := hz
    have hx' : ι (z'⁻¹ * l) ∈ coveredLeviPowerSubgroup B n σ := by
      have he : ι (z'⁻¹ * l) = x := by
        apply Subtype.ext
        change (z.val)⁻¹ * l.val = x.val
        have h1 := congrArg Subtype.val hzx
        change z.val * x.val = l.val at h1
        rw [← h1, inv_mul_cancel_left]
      rw [he]
      exact hx
    rw [← mul_inv_cancel_left z' l]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hz')
      (mem_sup_range_fineLeviPowerMap B S K H c m hB (z'⁻¹ * l) hx')
  have hdvd : (Kc.comap ι).index ∣ Kc.index := by
    rw [Subgroup.index_comap]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  have hKpos : 0 < Kc.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hpos : 0 < (Kc.comap ι).index := Nat.pos_of_dvd_of_pos hdvd hKpos
  exact (Nat.le_of_dvd hpos (Subgroup.index_dvd_of_le hle)).trans (Nat.le_of_dvd hKpos hdvd)

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))
  (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
  (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1) (hm₀ : ∀ g, m₀.cochain g = 1)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include mᵢ m₀ hS hC hm hmᵢ hm₀ in
/-- Every commutator of the covered fine Levi lies in the image of the power tuples, when all
comparison cochains are trivial. -/
theorem commutator_mem_range_fineLeviPowerMap (x y : leviPreimage C σ) :
    x * y * x⁻¹ * y⁻¹ ∈ (φQ).range :=
  coveredLeviPowerSubgroup_le_range_fineLeviPowerMap B S K H c m hB mᵢ m₀ hS hC hm hmᵢ hm₀
    (commutatorElement_mem_coveredLeviPowerSubgroup C n σ x y)

set_option maxHeartbeats 400000 in
include hn mᵢ m₀ hS hC hm hmᵢ hm₀ in
/-- **Endomorphisms on the power tuples.** Let `τB` be an irreducible genuine representation of
the covered fine Levi `L` on which its ambient center `Z` acts through `ω`. If all comparison
cochains are trivial, the endomorphisms of the pullback of `τB` to the power tuples form a
finite-dimensional space of dimension at most `[L : Z ⊔ φ(Q)]`. -/
theorem finiteDimensional_finrank_end_fineLeviPowerMap_le
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C)
    (hτB : letI := (D r).topology; τB.obj.IsIrreducible)
    (hω : letI := (D r).topology; ∀ (z : coveredLeviAmbientCenter C σ) (v : τB.obj),
      τB.obj.representation z v = (coveredLeviCenterCharacter C σ ω z : ℂ) • v) :
    letI := (D r).topology
    FiniteDimensional ℂ
        (IntertwiningMap (τB.obj.representation.comp φQ) (τB.obj.representation.comp φQ)) ∧
      Module.finrank ℂ
          (IntertwiningMap (τB.obj.representation.comp φQ) (τB.obj.representation.comp φQ)) ≤
        (coveredLeviAmbientCenter C σ ⊔ (φQ).range).index := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : Finite (rootsOfUnity n F) := inferInstance
  have : IsTopologicalGroup (σ).Extension := (D r).isTopologicalGroup
  have : SecondCountableTopology (σ).Extension := localSplit_secondCountableTopology _ (D r)
  have : SecondCountableTopology (leviPreimage C σ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hirr : τB.obj.representation.IsIrreducible := hτB
  have hschur := Clifford.finiteDimensional_finrank_end_le_one τB.obj.representation fun f =>
    (countableDimensionalSchur τB.obj.representation
      (Whittaker.MirabolicRigidity.rank_le_aleph0 _ τB.obj.isSmooth hτB) hτB f).exists
  have : FiniteDimensional ℂ (τB.obj.representation.IntertwiningMap τB.obj.representation) :=
    hschur.1
  have hcomm := commutator_mem_range_fineLeviPowerMap B S K H c m hB mᵢ m₀ hS hC hm hmᵢ hm₀
  have : (φQ).range.Normal := CommutatorTwistModel.normal_of_commutator_mem _ hcomm
  have : (coveredLeviAmbientCenter C σ ⊔ (φQ).range).Normal := Subgroup.sup_normal _ _
  have := finiteIndex_sup_range_fineLeviPowerMap B S K H c m hB hn mᵢ m₀ hS hC hm hmᵢ hm₀
  obtain ⟨hfd, hle⟩ := Clifford.finiteDimensional_finrank_restriction_end_le (φQ).range
    τB.obj.representation (coveredLeviAmbientCenter C σ) hschur.2 hcomm
    (coveredLeviCenterCharacter C σ ω) hω
  let e := Clifford.compIntertwiningMapEquivOfSurjective (φQ).rangeRestrict
    (φQ).rangeRestrict_surjective (τB.obj.representation.comp (φQ).range.subtype)
    (τB.obj.representation.comp (φQ).range.subtype)
  exact ⟨LinearEquiv.finiteDimensional e.symm, e.finrank_eq.trans_le hle⟩

end Langlands.KazhdanPatterson
