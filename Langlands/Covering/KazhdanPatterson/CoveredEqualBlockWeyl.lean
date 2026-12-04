import Langlands.Covering.KazhdanPatterson.CoveredEqualBlockCell
import Langlands.Covering.KazhdanPatterson.BlockPowerComparison
import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.GroupTheory.CentralCocycleMapCoordinates
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # The Weyl action on a covered equal-block Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape blockSum)
open Shahidi
open NormalizedTwoCocycle.Extension (inl projection conjugate_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (r + r) F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (hr : 0 < r)

local notation "B" => (twoBlocks r r hr hr)
local notation "L" => (leviPreimage B σ)
local notation "w" => (kpSignedBlockWeyl σ hn hr)

private theorem conjugate_projection_blockSum (g : σ.Extension) (a b : GeneralLinear r F)
    (hg : projection σ g = blockSum (a, b)) :
    projection σ (w * g * w⁻¹) = blockSum (b, a) := by
  rw [map_mul, map_mul, map_inv, projection_kpSignedBlockWeyl, hg]
  exact signedBlockWeyl_conjugate_blockSum a b

/-- The signed block swap normalizes the full covered Levi. -/
theorem kpSignedBlockWeyl_mem_normalizer : w ∈ Subgroup.normalizer L := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(twoBlockLeviEquiv hr hr F).symm (g 1, g 0), ?_⟩
    change (B).leviEmbedding F g = projection σ x at hg
    rw [twoBlocks_leviEmbedding] at hg ⊢
    exact (conjugate_projection_blockSum σ hn hr x (g 0) (g 1) hg.symm).symm
  · rintro ⟨g, hg⟩
    refine ⟨(twoBlockLeviEquiv hr hr F).symm (g 1, g 0), ?_⟩
    change (B).leviEmbedding F g = projection σ (w * x * w⁻¹) at hg
    change (B).leviEmbedding F ((twoBlockLeviEquiv hr hr F).symm (g 1, g 0)) = projection σ x
    rw [twoBlocks_leviEmbedding] at hg ⊢
    apply (MulAut.conj (signedBlockWeyl r F)).injective
    change signedBlockWeyl r F * blockSum (n := r) (m := r) (g 1, g 0) *
      (signedBlockWeyl r F)⁻¹ = signedBlockWeyl r F * projection σ x * (signedBlockWeyl r F)⁻¹
    rw [signedBlockWeyl_conjugate_blockSum (r := r) (R := F) (g 1) (g 0)]
    refine hg.trans ?_
    rw [map_mul, map_mul, map_inv, projection_kpSignedBlockWeyl]

/-- Conjugation by the signed Weyl element as an automorphism of the actual covered Levi. -/
def kpSignedBlockConjugation : L ≃* L :=
  (L).normalizerMonoidHom ⟨w, kpSignedBlockWeyl_mem_normalizer σ hn hr⟩

@[simp]
theorem kpSignedBlockConjugation_val (g : L) :
    (kpSignedBlockConjugation σ hn hr g).val = w * g.val * w⁻¹ := rfl

private theorem kpSignedBlockConjugation_blockProjection (g : L) :
    coveredLeviBlockProjection B σ (kpSignedBlockConjugation σ hn hr g) =
      (twoBlockLeviEquiv hr hr F).symm
        (coveredLeviBlockProjection B σ g 1, coveredLeviBlockProjection B σ g 0) := by
  apply (B).leviEmbedding_injective F
  rw [leviEmbedding_coveredLeviBlockProjection, kpSignedBlockConjugation_val,
    twoBlocks_leviEmbedding]
  exact conjugate_projection_blockSum σ hn hr g.val _ _
    ((leviEmbedding_coveredLeviBlockProjection B σ g).symm.trans
      (twoBlocks_leviEmbedding hr hr F (coveredLeviBlockProjection B σ g)))

@[simp]
theorem kpSignedBlockConjugation_blockProjection_zero (g : L) :
    coveredLeviBlockProjection B σ (kpSignedBlockConjugation σ hn hr g) 0 =
      coveredLeviBlockProjection B σ g 1 :=
  congrFun (kpSignedBlockConjugation_blockProjection σ hn hr g) 0

@[simp]
theorem kpSignedBlockConjugation_blockProjection_one (g : L) :
    coveredLeviBlockProjection B σ (kpSignedBlockConjugation σ hn hr g) 1 =
      coveredLeviBlockProjection B σ g 0 :=
  congrFun (kpSignedBlockConjugation_blockProjection σ hn hr g) 1

@[simp]
theorem kpSignedBlockConjugation_eq_self_of_mem_center (g : L)
    (hg : g.val ∈ Subgroup.center σ.Extension) : kpSignedBlockConjugation σ hn hr g = g := by
  apply Subtype.ext
  change w * g.val * w⁻¹ = g.val
  rw [Subgroup.mem_center_iff.mp hg w, mul_inv_cancel_right]

/-- Conjugation preserves the determinant-power subgroup of the covered Levi. -/
theorem kpSignedBlockConjugation_mem_power_iff (g : L) :
    kpSignedBlockConjugation σ hn hr g ∈ coveredLeviPowerSubgroup B n σ ↔
      g ∈ coveredLeviPowerSubgroup B n σ := by
  rw [coveredLeviPowerSubgroup, Subgroup.mem_comap, Subgroup.mem_comap,
    mem_blockPowerQuotientMap_ker_iff, mem_blockPowerQuotientMap_ker_iff,
    Fin.forall_fin_two, Fin.forall_fin_two,
    kpSignedBlockConjugation_blockProjection_zero, kpSignedBlockConjugation_blockProjection_one]
  change coveredLeviBlockProjection B σ g 1 ∈ determinantPowerSubgroup n r F ∧
      coveredLeviBlockProjection B σ g 0 ∈ determinantPowerSubgroup n r F ↔
    coveredLeviBlockProjection B σ g 0 ∈ determinantPowerSubgroup n r F ∧
      coveredLeviBlockProjection B σ g 1 ∈ determinantPowerSubgroup n r F
  exact and_comm

variable (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

include hn hr hA in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coverBlockHom_eq_on_determinantPower
    (η : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (p : GeneralLinear r F →* GeneralLinear (r + r) F) (f g : (η).Extension →* σ.Extension)
    (hf : ∀ a, f (inl η a) = inl σ a) (hg : ∀ a, g (inl η a) = inl σ a)
    (hfp : ∀ x, (f x).right = p x.right) (hgp : ∀ x, (g x).right = p x.right)
    (x : (η).Extension) (hx : x.right ∈ determinantPowerSubgroup n r F) : f x = g x := by
  let d := CentralTwoCocycle.mapDataOfHom η σ p f hf hfp
  let e := CentralTwoCocycle.mapDataOfHom η σ p g hg hgp
  let χ := CentralTwoCocycle.mapDataRatio η σ p d e
  let z : BlockPowerLevi B n F := Pi.mulSingle 0 ⟨x.right, hx⟩
  have he := DFunLike.congr_fun (blockPowerInclusion_character_eq_one B n hn hA
    (χ.comp (Pi.evalMonoidHom (fun i => GeneralLinear ((B).size i) F) 0))) z
  have hχ : χ x.right = 1 := he
  have h := CentralTwoCocycle.mapDataHom_eq_of_ratio_eq_one η σ p d e x hχ
  simpa [d, e] using h

variable (κ : ∀ t, CentralTwoCocycle (GeneralLinear t F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "κs" => (fun i : Fin 2 => κ (BlockShape.size B i))
local notation "η" => (CentralTwoCocycle.pointwiseMul (κ r) (determinantTwist H c))
local notation "Comparison" => (NormalizedTwoCocycle.MapData (blockLeviCocycle B κs H c)
  σ (MonoidHom.id (rootsOfUnity n F)) (BlockShape.leviEmbedding B F))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coveredLeviBlockInclusion_inl_to_ambient (m : Comparison) (i : Fin 2)
    (a : rootsOfUnity n F) :
    (coveredLeviBlockInclusion B σ κs H c m i (inl (twistedBlockCocycle B κs H c i) a)).val =
      inl σ a := by
  change m.toMonoidHom (twistedBlockInclusion B κs H c i
    (inl (twistedBlockCocycle B κs H c i) a)) = _
  have hk : twistedBlockInclusion B κs H c i (inl (twistedBlockCocycle B κs H c i) a) =
      inl (blockLeviCocycle B κs H c) a :=
    NormalizedTwoCocycle.Extension.ext rfl (map_one (leviBlockInclusion B i))
  rw [hk]
  exact m.toMonoidHom_inl a

include hA in
/-- On determinant-power inputs the Weyl conjugate of each actual block inclusion
is exactly the other block inclusion. The comparison is independent of the lift's
coefficient coordinate and holds for the supplied full Levi comparison. -/
theorem kpSignedBlockConjugation_blockInclusion_of_power (m : Comparison)
    (x : (η).Extension) (hx : x.right ∈ determinantPowerSubgroup n r F) :
    kpSignedBlockConjugation σ hn hr (coveredLeviBlockInclusion B σ κs H c m 0 x) =
      coveredLeviBlockInclusion B σ κs H c m 1 x ∧
    kpSignedBlockConjugation σ hn hr (coveredLeviBlockInclusion B σ κs H c m 1 x) =
      coveredLeviBlockInclusion B σ κs H c m 0 x := by
  let j₀ : (η).Extension →* σ.Extension := (L).subtype.comp (coveredLeviBlockInclusion B σ κs H c m 0)
  let j₁ : (η).Extension →* σ.Extension := (L).subtype.comp (coveredLeviBlockInclusion B σ κs H c m 1)
  let p₀ : GeneralLinear r F →* GeneralLinear (r + r) F :=
    ((B).leviEmbedding F).comp (leviBlockInclusion B 0)
  let p₁ : GeneralLinear r F →* GeneralLinear (r + r) F :=
    ((B).leviEmbedding F).comp (leviBlockInclusion B 1)
  have hp₀ (a : GeneralLinear r F) : p₀ a = blockSum (a, 1) := by
    change (B).leviEmbedding F (leviBlockInclusion B 0 a) = _
    rw [twoBlocks_leviEmbedding]
    rfl
  have hp₁ (a : GeneralLinear r F) : p₁ a = blockSum (1, a) := by
    change (B).leviEmbedding F (leviBlockInclusion B 1 a) = _
    rw [twoBlocks_leviEmbedding]
    rfl
  have h₀p (t : (η).Extension) : (j₀ t).right = p₀ t.right := rfl
  have h₁p (t : (η).Extension) : (j₁ t).right = p₁ t.right := rfl
  have h₀ (a : rootsOfUnity n F) : j₀ (inl η a) = inl σ a :=
    coveredLeviBlockInclusion_inl_to_ambient σ hr κ H c m 0 a
  have h₁ (a : rootsOfUnity n F) : j₁ (inl η a) = inl σ a :=
    coveredLeviBlockInclusion_inl_to_ambient σ hr κ H c m 1 a
  let e := (MulAut.conj w).toMonoidHom
  have he₀ (a : rootsOfUnity n F) : (e.comp j₀) (inl η a) = inl σ a := by
    change w * j₀ (inl η a) * w⁻¹ = _
    rw [h₀]
    exact conjugate_inl σ w a
  have he₁ (a : rootsOfUnity n F) : (e.comp j₁) (inl η a) = inl σ a := by
    change w * j₁ (inl η a) * w⁻¹ = _
    rw [h₁]
    exact conjugate_inl σ w a
  have hp₀' (t : (η).Extension) : ((e.comp j₀) t).right = p₁ t.right := by
    change projection σ (w * j₀ t * w⁻¹) = p₁ t.right
    rw [hp₁]
    exact conjugate_projection_blockSum σ hn hr (j₀ t) t.right 1 ((h₀p t).trans (hp₀ _))
  have hp₁' (t : (η).Extension) : ((e.comp j₁) t).right = p₀ t.right := by
    change projection σ (w * j₁ t * w⁻¹) = p₀ t.right
    rw [hp₀]
    exact conjugate_projection_blockSum σ hn hr (j₁ t) 1 t.right ((h₁p t).trans (hp₁ _))
  exact ⟨Subtype.ext (coverBlockHom_eq_on_determinantPower σ hn hr hA η p₁ (e.comp j₀) j₁
      he₀ h₁ hp₀' h₁p x hx),
    Subtype.ext (coverBlockHom_eq_on_determinantPower σ hn hr hA η p₀ (e.comp j₁) j₀
      he₁ h₀ hp₁' h₀p x hx)⟩

end Langlands.KazhdanPatterson
