import Langlands.Covering.KazhdanPatterson.KPBlockPowerCount

/-! # Equalities of the power indices

Let `B` be a block shape of `r`, `S` a refinement of its blocks and `C = B.flatten S`. Write `L`
and `M_B` for the covered Levis of `C` and `B`, `M` for the product of the covered refined Levis,
`Ĝ` for the product of the block covers, `N̂` for its power tuples, `Q = N̂ ∩ M` and
`φ = fineLeviPowerMap : Q → L`.

* `index_sup_range_fineLeviPowerMap_eq`: `[L : Z_L ⊔ φ(Q)] = [M_B : Z_B ⊔ N_B]`, where `Z_L`, `Z_B`
  are the ambient centres and `N_B` the covered determinant-power subgroup of `M_B`.
* `index_sup_blockCoverPowerSubgroup_eq`: `[M : Ẑ_M ⊔ Q] = [Ĝ : Ẑ ⊔ N̂]`, where `Ẑ` is the tuples
  of central elements.
-/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] {r n : ℕ}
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
local notation "N̂" => blockCoverPowerSubgroup B n κ H c
local notation "Q" => (N̂).subgroupOf M
local notation "Ẑ" => Subgroup.pi Set.univ fun i => Subgroup.center ((G) (B.size i)).Extension

/-- The central tuples times the power tuples of the product of the covered refined Levis have
the same index there as the central tuples times the power tuples in the product of the block
covers. -/
theorem index_sup_blockCoverPowerSubgroup_eq :
    ((Ẑ).subgroupOf M ⊔ Q).index = ((Ẑ) ⊔ N̂).index := by
  set Kh := (Ẑ) ⊔ N̂ with hKh
  have : Kh.Normal := CommutatorTwistModel.normal_of_commutator_mem _ fun x y =>
    Subgroup.mem_sup_right (commutator_mem_blockCoverPowerSubgroup B K H c x y)
  let f : M →* (∀ i, ((G) (B.size i)).Extension) ⧸ Kh := (QuotientGroup.mk' Kh).comp (M).subtype
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    choose m hm hk using fun i =>
      exists_mem_leviPreimage_inv_mul_mem_powerFactorPreimage B S K H c i (g i)
    refine ⟨⟨m, fun i _ => hm i⟩, ?_⟩
    show ((m : ∀ i, ((G) (B.size i)).Extension) : _ ⧸ Kh) = g
    exact QuotientGroup.eq.mpr
      (Subgroup.mem_sup_right ((mem_blockCoverPowerSubgroup_iff B n κ H c _).mpr hk))
  have hidx : ((⊥ : Subgroup (_ ⧸ Kh)).comap f).index = Kh.index := by
    rw [Subgroup.index_comap_of_surjective _ hf, Subgroup.index_bot, ← Subgroup.index_eq_card]
  have heq : (Ẑ).subgroupOf M ⊔ Q = (⊥ : Subgroup (_ ⧸ Kh)).comap f := by
    apply le_antisymm
    · refine sup_le (fun x hx => ?_) (fun x hx => ?_) <;> rw [Subgroup.mem_comap, Subgroup.mem_bot] <;>
        change ((x : ∀ i, ((G) (B.size i)).Extension) : _ ⧸ Kh) = 1 <;>
        rw [QuotientGroup.eq_one_iff]
      · exact Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.mp hx)
      · exact Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mp hx)
    · intro x hx
      rw [Subgroup.mem_comap, Subgroup.mem_bot] at hx
      change ((x : ∀ i, ((G) (B.size i)).Extension) : _ ⧸ Kh) = 1 at hx
      rw [QuotientGroup.eq_one_iff] at hx
      obtain ⟨z, hz, y, hy, hzy⟩ := Subgroup.mem_sup_of_normal_right.mp hx
      have hzM : z ∈ M := fun i _ => center_le_leviPreimage (S i) _ (hz i (Set.mem_univ i))
      let z' : M := ⟨z, hzM⟩
      have hz' : z' ∈ (Ẑ).subgroupOf M := Subgroup.mem_subgroupOf.mpr hz
      have hy' : z'⁻¹ * x ∈ Q := by
        rw [Subgroup.mem_subgroupOf]
        have h1 : ((z'⁻¹ * x : M) : ∀ i, ((G) (B.size i)).Extension) = y := by
          change z⁻¹ * (x : ∀ i, ((G) (B.size i)).Extension) = y
          rw [← hzy, inv_mul_cancel_left]
        rw [h1]
        exact hy
      rw [← mul_inv_cancel_left z' x]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hz') (Subgroup.mem_sup_right hy')
  rw [heq, hidx]

variable (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)

local notation "φQ" => fineLeviPowerMap B S K H c m hB

/-- The ambient centre times the image of the power tuples has the same index in the covered fine
Levi as the ambient centre times the covered determinant-power subgroup in the covered coarse
Levi. -/
theorem index_sup_range_fineLeviPowerMap_eq :
    (coveredLeviAmbientCenter C σ ⊔ (φQ).range).index =
      (coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B n σ).index := by
  let ι := Subgroup.inclusion (leviPreimage_flatten_le B S σ)
  set Kc := coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B n σ with hKc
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
  have hge : coveredLeviAmbientCenter C σ ⊔ (φQ).range ≤ Kc.comap ι := by
    refine sup_le (fun z hz => Subgroup.mem_sup_left (show ι z ∈ coveredLeviAmbientCenter B σ from hz))
      ?_
    rintro _ ⟨q, rfl⟩
    apply Subgroup.mem_sup_right
    have he : ι (φQ q) = blockCoverLift B κ H c σ m q.val.val := Subtype.ext rfl
    rw [he]
    exact (blockCoverLift_mem_coveredLeviPowerSubgroup_iff B K H c m _).mpr
      (Subgroup.mem_subgroupOf.mp q.property)
  let f : leviPreimage C σ →* leviPreimage B σ ⧸ Kc := (QuotientGroup.mk' Kc).comp ι
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hex : ∀ i, ∃ m' ∈ leviPreimage (S i) ((G) (B.size i)),
        determinant (projection ((G) (B.size i)) m') =
          determinant (coveredLeviBlockProjection B σ g i) :=
      fun i => exists_leviPreimage_determinant ((G) (B.size i)) (S i) (B.positive i) _
    choose mm hmm hdet using hex
    let w : M := ⟨mm, fun i _ => hmm i⟩
    refine ⟨fineLeviLift B S K H c m w, ?_⟩
    have he : ι (fineLeviLift B S K H c m w) = blockCoverLift B κ H c σ m mm := Subtype.ext rfl
    have hproj : coveredLeviBlockProjection B σ (blockCoverLift B κ H c σ m mm) =
        fun i => projection ((G) (B.size i)) (mm i) :=
      B.leviEmbedding_injective F ((leviEmbedding_coveredLeviBlockProjection B σ _).trans rfl)
    show ((ι (fineLeviLift B S K H c m w) : leviPreimage B σ) : leviPreimage B σ ⧸ Kc) = g
    refine QuotientGroup.eq.mpr (Subgroup.mem_sup_right ?_)
    rw [he]
    change coveredLeviBlockProjection B σ ((blockCoverLift B κ H c σ m mm)⁻¹ * g) ∈
      (blockPowerQuotientMap (F := F) B n).ker
    rw [mem_blockPowerQuotientMap_ker_iff]
    intro i
    rw [map_mul, map_inv, hproj]
    refine (mem_determinantPowerSubgroup _ _ _).mpr ⟨1, ?_⟩
    rw [one_pow, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, hdet i, inv_mul_cancel]
  have hker : (⊥ : Subgroup (leviPreimage B σ ⧸ Kc)).comap f = Kc.comap ι := by
    ext l
    rw [Subgroup.mem_comap, Subgroup.mem_bot, Subgroup.mem_comap]
    change ((ι l : leviPreimage B σ) : leviPreimage B σ ⧸ Kc) = 1 ↔ ι l ∈ Kc
    exact QuotientGroup.eq_one_iff _
  have hidx : ((⊥ : Subgroup (leviPreimage B σ ⧸ Kc)).comap f).index = Kc.index := by
    rw [Subgroup.index_comap_of_surjective _ hf, Subgroup.index_bot, ← Subgroup.index_eq_card]
  rw [← le_antisymm hle hge, ← hker, hidx]

end Langlands.KazhdanPatterson
