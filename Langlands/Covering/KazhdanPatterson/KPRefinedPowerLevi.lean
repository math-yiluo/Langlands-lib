import Langlands.Covering.KazhdanPatterson.AmbientPowerLevi
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly
import Langlands.Covering.KazhdanPatterson.Torus
import Langlands.Representation.Classification.ParabolicConeSubgroupProof
import Langlands.Representation.Geometric.FlattenedLevi

/-! # The determinant-power condition for a refinement of a covered Levi -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant reindex)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open Geometric (BlockRefinement flattenedLeviEquiv flattenedLeviEquiv_embedding
  flattenedLeviEquiv_symm_embedding flattenedLeviProductEquiv flattenedLeviProductEquiv_apply
  mem_refinedLevi)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe uF uA

variable {F : Type uF} [Field F] {r : ℕ} (B : BlockShape r) (S : BlockRefinement B) (e : ℕ)

/-- For each coarse block `i`, the elements of the Levi of the refinement `S i`
whose assembled matrix in the coarse block (their image under
`(S i).leviEmbedding F`) has determinant an `e`-th power. -/
abbrev RelativeBlockPowerLevi :=
  ∀ i : Fin B.length, (determinantPowerSubgroup e (B.size i) F).comap ((S i).leviEmbedding F)

/-- The nested block embedding, with the determinant-power condition on the
coarse blocks. -/
def relativeBlockPowerInclusion : RelativeBlockPowerLevi (F := F) B S e →* BlockPowerLevi B e F where
  toFun x i := ⟨(S i).leviEmbedding F (x i).val, (x i).property⟩
  map_one' := funext fun i => Subtype.ext (map_one ((S i).leviEmbedding F))
  map_mul' x y := funext fun i => Subtype.ext (map_mul ((S i).leviEmbedding F) (x i).val (y i).val)

private theorem flattenedLeviEmbedding (m : (B.flatten S).Levi F) :
    B.leviEmbedding F (fun i => (S i).leviEmbedding F (flattenedLeviProductEquiv F B S m i)) =
      (B.flatten S).leviEmbedding F m :=
  flattenedLeviEquiv_embedding F B S m

/-- The relative determinant-power group is the intersection of the refined
Levi with the determinant-power subgroup of the coarse Levi. -/
theorem range_relativeBlockPowerEmbedding :
    ((blockPowerEmbedding (F := F) B e).comp (relativeBlockPowerInclusion B S e)).range =
      (B.flatten S).leviSubgroup F ⊓ (blockPowerEmbedding (F := F) B e).range := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨(flattenedLeviProductEquiv F B S).symm (fun i => (x i).val), ?_⟩,
      ⟨relativeBlockPowerInclusion B S e x, rfl⟩⟩
    have h := flattenedLeviEmbedding B S ((flattenedLeviProductEquiv F B S).symm
      (fun i => (x i).val))
    rw [MulEquiv.apply_symm_apply] at h
    exact h.symm
  · rintro ⟨⟨m, hm⟩, ⟨x, hx⟩⟩
    let z := flattenedLeviProductEquiv F B S m
    have h : B.leviEmbedding F (fun i => (S i).leviEmbedding F (z i)) = g :=
      (flattenedLeviEmbedding B S m).trans hm
    have hblocks : (fun i => (S i).leviEmbedding F (z i)) = blockPowerInclusion B e x :=
      (B.leviEmbedding_injective F) (h.trans hx.symm)
    refine ⟨fun i => ⟨z i, ?_⟩, h⟩
    change (S i).leviEmbedding F (z i) ∈ determinantPowerSubgroup e (B.size i) F
    rw [congrFun hblocks i]
    exact (x i).property

private theorem determinant_reindex {a b : ℕ} (f : Fin a ≃ Fin b) (x : GeneralLinear a F) :
    determinant (reindex f x) = determinant x := by
  apply Units.ext
  change Matrix.det (Matrix.reindex f f _) = Matrix.det _
  rw [Matrix.det_reindex_self]

/-- Fine blockwise powers also satisfy the coarse blockwise condition. -/
theorem range_blockPowerEmbedding_flatten_le :
    (blockPowerEmbedding (F := F) (B.flatten S) e).range ≤
      (B.flatten S).leviSubgroup F ⊓ (blockPowerEmbedding (F := F) B e).range := by
  rintro g ⟨x, rfl⟩
  let m := blockPowerInclusion (B.flatten S) e x
  let z := flattenedLeviProductEquiv F B S m
  refine ⟨⟨m, rfl⟩, ⟨fun i => ⟨(S i).leviEmbedding F (z i), ?_⟩,
    flattenedLeviEmbedding B S m⟩⟩
  change determinant ((S i).leviEmbedding F (z i)) ∈ (powMonoidHom (α := Fˣ) e).range
  rw [determinant_leviEmbedding_eq_prod]
  apply Subgroup.prod_mem
  intro j _
  let k := B.flattenBlockEquiv S ⟨i, j⟩
  change determinant (flattenedLeviProductEquiv F B S m i j) ∈ (powMonoidHom (α := Fˣ) e).range
  rw [flattenedLeviProductEquiv_apply, determinant_reindex]
  exact (x k).property

variable {A : Type uA} [CommGroup A] (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- Taking preimages identifies the relative power subgroup in the cover. -/
theorem relativeBlockPowerPreimage_eq :
    (((blockPowerEmbedding (F := F) B e).comp (relativeBlockPowerInclusion B S e)).range.comap
      (projection σ)) = leviPreimage (B.flatten S) σ ⊓ powerLeviPreimage B e σ := by
  rw [range_relativeBlockPowerEmbedding, Subgroup.comap_inf]
  rfl

/-- The power subgroup for the refinement lies in the relative power subgroup
used to compare the two covers of the refined Levi. -/
theorem powerLeviPreimage_flatten_le :
    powerLeviPreimage (B.flatten S) e σ ≤
      leviPreimage (B.flatten S) σ ⊓ powerLeviPreimage B e σ := by
  rw [← relativeBlockPowerPreimage_eq, range_relativeBlockPowerEmbedding]
  exact Subgroup.comap_mono (range_blockPowerEmbedding_flatten_le B S e)

/-- The covered fine Levi meets every coset of the coarse blockwise
determinant-power subgroup in the covered coarse Levi. -/
theorem leviPreimage_factor_refined_power (x : leviPreimage B σ) :
    ∃ (y : leviPreimage (B.flatten S) σ) (z : powerLeviPreimage B e σ),
      (x : σ.Extension) = (y : σ.Extension) * (z : σ.Extension) := by
  classical
  obtain ⟨m, hm⟩ := x.property
  let t (i : Fin B.length) : Fin (B.size i) → Fˣ :=
    Pi.mulSingle ⟨0, B.positive i⟩ (determinant (m i))
  let d : B.Levi F := fun i => diagonalUnits (t i)
  have hd (i : Fin B.length) : determinant (d i) = determinant (m i) := by
    change determinant (diagonalUnits (t i)) = determinant (m i)
    rw [determinant_diagonalUnits, diagonalDeterminant_apply, Fintype.prod_pi_mulSingle']
  have hfine (i : Fin B.length) : d i ∈ (S i).leviSubgroup F := by
    rw [mem_leviSubgroup_iff_blockIndex]
    intro a b hab
    have hne : a ≠ b := fun he => hab (congrArg (Geometric.blockIndex (S i)) he)
    change (diagonalUnits (t i)).val a b = 0
    rw [diagonalUnits_val, Matrix.diagonal_apply_ne _ hne]
  let d' : Geometric.refinedLevi F B S := ⟨d, (mem_refinedLevi F B S d).mpr hfine⟩
  obtain ⟨y, hy⟩ := projection_surjective σ (B.leviEmbedding F d)
  have hy' : y ∈ leviPreimage (B.flatten S) σ :=
    ⟨(flattenedLeviEquiv F B S).symm d',
      (flattenedLeviEquiv_symm_embedding F B S d').trans hy.symm⟩
  let p : BlockPowerLevi B e F := fun i => ⟨(d i)⁻¹ * m i, by
    rw [mem_determinantPowerSubgroup]
    exact ⟨1, by rw [map_mul, map_inv, hd, inv_mul_cancel, one_pow]⟩⟩
  have hz : y⁻¹ * (x : σ.Extension) ∈ powerLeviPreimage B e σ := by
    refine ⟨p, ?_⟩
    change B.leviEmbedding F (d⁻¹ * m) = projection σ (y⁻¹ * (x : σ.Extension))
    rw [map_mul (B.leviEmbedding F), map_inv (B.leviEmbedding F),
      map_mul (projection σ), map_inv (projection σ), hy, ← hm]
  exact ⟨⟨y, hy'⟩, ⟨y⁻¹ * (x : σ.Extension), hz⟩, (mul_inv_cancel_left y (x : σ.Extension)).symm⟩

end Langlands.KazhdanPatterson
