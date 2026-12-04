import Langlands.Covering.KazhdanPatterson.BlockCoverConjugation
import Langlands.Covering.KazhdanPatterson.RefinedCoverRadical
import Langlands.Covering.KazhdanPatterson.CoverLeviPowerCosets

/-! # Power cosets and radicals in a product of block covers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)

set_option quotPrecheck false

local notation "σᵢ" => fun i => twistedBlockCocycle B κ H c i
local notation "N" => blockCoverPowerSubgroup B e κ H c

/-- The power subgroup of the full product of block covers is the product
of the individual power subgroups. -/
def blockCoverPowerCoordinates : N ≃* ∀ i, powerFactorPreimage B e κ H c i where
  toFun x i := ⟨x.val i, (mem_blockCoverPowerSubgroup_iff B e κ H c x.val).mp x.property i⟩
  invFun x := ⟨fun i => (x i).val,
    (mem_blockCoverPowerSubgroup_iff B e κ H c _).mpr fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- In the full product of block covers the relative radical is the product
of the individual split block radicals. -/
def blockCoverRefinedRadical : Subgroup (∀ i, ((σᵢ) i).Extension) :=
  Subgroup.pi Set.univ (fun i => (blockRadicalSection e he hexp (S i) ((σᵢ) i)).val.range)

/-- The block radicals lie in the determinant-power subgroup of the product. -/
theorem blockCoverRefinedRadical_le_power :
    blockCoverRefinedRadical B S e he hexp κ H c ≤ N := by
  intro x hx
  apply (mem_blockCoverPowerSubgroup_iff B e κ H c x).mpr
  intro i
  obtain ⟨u, hu⟩ := hx i (Set.mem_univ _)
  rw [← hu]
  exact (refinedPowerFactorRadicalHom B S e he hexp κ H c i u).property

variable (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F))
  (hB : 0 < B.length)

/-- In the ambient power Levi the product projection is a surjection. -/
def blockCoverPowerProjection : N →* coveredLeviPowerSubgroup B e σ :=
  (coveredLeviPowerEquiv B e σ).toMonoidHom.comp
    ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection.comp
      (blockCoverPowerCoordinates B e κ H c).toMonoidHom)

theorem blockCoverPowerProjection_surjective :
    Function.Surjective (blockCoverPowerProjection B e hexp κ H c σ m hB) :=
  (coveredLeviPowerEquiv B e σ).surjective.comp
    ((localAmbientPowerPresentation B e κ H c σ m hexp hB).surjective.comp
      (blockCoverPowerCoordinates B e κ H c).surjective)

/-- The projection on the full product radical has image equal to the
split relative radical in the coarse Levi. -/
theorem range_blockCoverPowerProjection_refinedRadical :
    (((coveredLeviPowerSubgroup B e σ).subtype.comp
      (blockCoverPowerProjection B e hexp κ H c σ m hB)).comp
        (Subgroup.inclusion (blockCoverRefinedRadical_le_power B S e he hexp κ H c))).range =
      refinedCoveredRadical B S e he hexp σ := by
  let U := blockCoverRefinedRadical B S e he hexp κ H c
  let R (i : Fin B.length) := refinedPowerFactorRadicalHom B S e he hexp κ H c i
  let Q := Subgroup.pi Set.univ (fun i => (R i).range)
  let p := coarsePowerProjection B e hexp κ H c σ m hB
  have hmap := map_coarsePowerProjection_refinedRadical B S e he hexp κ H c σ m hB
  ext x
  rw [← hmap]
  constructor
  · rintro ⟨u, rfl⟩
    let y := blockCoverPowerCoordinates B e κ H c (Subgroup.inclusion
      (blockCoverRefinedRadical_le_power B S e he hexp κ H c) u)
    have hy : y ∈ Q := by
      intro i hi
      obtain ⟨w, hw⟩ := u.property i hi
      exact ⟨w, Subtype.ext hw⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have h : (fun i => (y i).val) ∈ U := by
      intro i hi
      obtain ⟨w, hw⟩ := hy i hi
      exact ⟨w, congrArg Subtype.val hw⟩
    exact ⟨⟨fun i => (y i).val, h⟩, rfl⟩

private theorem exists_mul_determinantPowerPreimage {s : ℕ} (C : BlockShape s)
    (hs : 0 < s) (τ : CentralTwoCocycle (GeneralLinear s F) A) (x : τ.Extension) :
    ∃ (y : leviPreimage C τ) (z : determinantPowerPreimage τ e), x = y.val * z.val := by
  let a := determinant (projection τ x)
  let d : Fin s → Fˣ := Pi.mulSingle ⟨0, hs⟩ a
  obtain ⟨y, hy⟩ := projection_surjective τ (diagonalUnits d)
  have hdet : determinant (projection τ y) = a := by
    rw [hy, determinant_diagonalUnits, diagonalDeterminant_apply, Fintype.prod_pi_mulSingle']
  have hz : y⁻¹ * x ∈ determinantPowerPreimage τ e := by
    change projection τ (y⁻¹ * x) ∈ determinantPowerSubgroup e s F
    rw [mem_determinantPowerSubgroup]
    refine ⟨1, ?_⟩
    rw [map_mul, map_inv, map_mul, map_inv, hdet, one_pow]
    exact (inv_mul_cancel a).symm
  refine ⟨⟨y, ?_⟩, ⟨y⁻¹ * x, hz⟩, by change x = y * (y⁻¹ * x); group⟩
  change projection τ y ∈ C.leviSubgroup F
  rw [hy]
  exact diagonalUnits_mem_leviSubgroup C d

section Local

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (κ₀ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity e F))
  (H₀ : Fˣ →* Fˣ →* rootsOfUnity e F)
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ₀ H₀ c i)))

local notation "Cᵢ" => fun i => twistedBlockCocycle B κ₀ H₀ c i
local notation "heA" => (fun a : rootsOfUnity e F => Subtype.ext a.property)

include Dᵢ in
/-- Determinant-power cosets in the product of block covers have
representatives in the normalizer of the product relative radical. -/
theorem blockCover_exists_normalizer_mul_power (x : ∀ i, ((Cᵢ) i).Extension) :
    ∃ (y : Subgroup.normalizer (blockCoverRefinedRadical B S e he heA κ₀ H₀ c))
      (z : blockCoverPowerSubgroup B e κ₀ H₀ c), x = y.val * z.val := by
  have h (i : Fin B.length) :=
    exists_mul_determinantPowerPreimage e (S i) (B.positive i) ((Cᵢ) i) (x i)
  choose y z hz using h
  refine ⟨⟨fun i => (y i).val, ?_⟩, ⟨fun i => (z i).val, ?_⟩, funext hz⟩
  · apply Subgroup.mem_normalizer_iff.mpr
    intro u
    have hN (i : Fin B.length) :
        (y i).val ∈ Subgroup.normalizer ((blockRadicalSection e he heA (S i) ((Cᵢ) i)).val.range) := by
      let : TopologicalSpace ((Cᵢ) i).Extension := (Dᵢ i).topology
      let T := kpParabolicTriple ((Cᵢ) i) (Dᵢ i) he (S i)
      exact T.isSemidirectDecomposition.levi_le_normalizer (y i).property
    exact ⟨fun hu i hi => (Subgroup.mem_normalizer_iff.mp (hN i) (u i)).mp (hu i hi),
      fun hu i hi => (Subgroup.mem_normalizer_iff.mp (hN i) (u i)).mpr (hu i hi)⟩
  · exact (mem_blockCoverPowerSubgroup_iff B e κ₀ H₀ c _).mpr fun i => (z i).property

end Local

end Langlands.KazhdanPatterson
