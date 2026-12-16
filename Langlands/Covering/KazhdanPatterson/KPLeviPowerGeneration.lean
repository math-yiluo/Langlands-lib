import Langlands.Covering.KazhdanPatterson.KPLeviPowerIntertwiner
import Langlands.Covering.KazhdanPatterson.KPCuspidalGlobalCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPBlockCoverDetection
import Langlands.Covering.KazhdanPatterson.BlockScalarCommutator
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure

/-! # Scalar generation for the two Levi power maps -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape determinant scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open ProductDetection (powerBlockHom)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {r n : ℕ} (B : BlockShape r) {c : ℤ}
  {G J : Type} [Group G] [Group J]

/-- A power map into a cover of the linear Levi. Its image is precisely the preimage
of the blockwise determinant powers, centralized by lifts of the linear centre. -/
def IsKPLeviPowerMap (n : ℕ) (π : G →* B.Levi F) (α : J →* G) : Prop :=
  Function.Surjective π ∧ α.range = (blockPowerQuotientMap (F := F) B n).ker.comap π ∧
  ∀ z, π z ∈ Subgroup.center (B.Levi F) → ∀ h, Commute z (α h)

namespace IsKPLeviPowerMap

variable {B} {π : G →* B.Levi F} {α : J →* G}

theorem coprime (h1 : KPMezoAssumptionOne n r c) (i : Fin B.length) : n.Coprime (B.size i) := by
  by_cases hi : 1 < B.size i
  · apply (h1 _ hi _).1
    exact (Finset.single_le_sum (f := B.size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq B.sum_eq
  · have := B.positive i
    rw [show B.size i = 1 by omega]
    exact Nat.coprime_one_right _

/-- A scalar correction of a determinant, chosen as a power of that determinant. -/
theorem correction {m : ℕ} (h : n.Coprime m) (a : Fˣ) :
    (a ^ n.gcdA m) ^ n = a * ((a ^ n.gcdB m) ^ m)⁻¹ := by
  have hbez := Nat.gcd_eq_gcd_ab n m
  rw [h.gcd_eq_one, Nat.cast_one] at hbez
  rw [eq_mul_inv_iff_mul_eq, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    ← zpow_add,mul_comm (n.gcdA m),mul_comm (n.gcdB m),← hbez,zpow_one]

/-- Mezo's first assumption suffices to generate the whole cover by the power
image and lifts of the linear centre. -/
theorem generation (ha : IsKPLeviPowerMap B n π α) (h1 : KPMezoAssumptionOne n r c) :
    KPScalarGeneration α := by
  intro g
  let a (i : Fin B.length) := determinant (π g i) ^ n.gcdB (B.size i)
  obtain ⟨s,hs⟩ := ha.1 (B.blockScalarLevi F a)
  have hg : g * s⁻¹ ∈ α.range := by
    rw [ha.2.1,Subgroup.mem_comap,map_mul,map_inv,hs,mem_blockPowerQuotientMap_ker_iff]
    intro i
    rw [mem_determinantPowerSubgroup]
    refine ⟨determinant (π g i) ^ n.gcdA (B.size i),?_⟩
    change _ = determinant (π g i * (scalar (a i))⁻¹)
    rw [map_mul,map_inv,determinant_scalar_eq_pow]
    exact correction (coprime h1 i) _
  obtain ⟨h,hh⟩ := hg
  refine ⟨h,s,by rw [hh,inv_mul_cancel_right],ha.2.2 s ?_⟩
  rw [hs]
  exact B.blockScalarLevi_mem_center F a

/-- The image has finite index over a local field of characteristic prime to the degree. -/
theorem finiteIndex [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ha : IsKPLeviPowerMap B n π α) (hn : (n : F) ≠ 0) : α.range.FiniteIndex := by
  rw [ha.2.1]
  let Q (i : Fin B.length) := GeneralLinear (B.size i) F ⧸ determinantPowerSubgroup n (B.size i) F
  let : ∀ i, Finite (Q i) := fun i => by
    let := determinantPowerSubgroup_finiteIndex n hn (B.size i)
    exact Subgroup.finite_quotient_of_finiteIndex
  let q := blockPowerQuotientMap (F := F) B n
  let : Finite q.range := inferInstanceAs (Finite {x : ∀ i, Q i // x ∈ q.range})
  exact inferInstanceAs (q.ker.comap π).FiniteIndex

end IsKPLeviPowerMap

section Covers
variable [NeZero n] (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id _)
    (B.leviEmbedding F)) (hB : 0 < B.length)
  (hτ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)

local notation "C" => twistedBlockCocycle B κ H c
local notation "N" => blockCoverPowerSubgroup B n κ H c
local notation "M" => coveredLeviPowerSubgroup B n σ
local notation "φ" => powerBlockHom B hA κ H c σ m hB

omit [NeZero n] in
include hn hA hτ hskew in
/-- The inclusion of the blockwise power subgroup into the product of covers. -/
theorem block_isKPLeviPowerMap :
    IsKPLeviPowerMap B n (blockCoverProjection B κ H c) (N).subtype := by
  refine ⟨fun g => ⟨fun i => sectionMap (C i) (g i),rfl⟩, (N).range_subtype,?_⟩
  intro z hz h
  rw [Subgroup.center_pi] at hz
  have hh := (mem_blockCoverPowerSubgroup_iff B n κ H c h.val).mp h.property
  apply Commute.symm
  apply funext
  intro i
  exact Subgroup.mem_centralizer_iff.mp
    (centerPreimage_le_centralizer H c (C i) (hτ i) hskew n hn hA
      (show z i ∈ centerPreimage (C i) from hz i (Set.mem_univ i))) (h.val i) (hh i)

omit [NeZero n] in
theorem powerBlockHom_range : (φ).range = M := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact (blockCoverPowerProjection B n hA κ H c σ m hB t).property
  · intro hx
    obtain ⟨t, ht⟩ := blockCoverPowerProjection_surjective B n hA κ H c σ m hB ⟨x,hx⟩
    exact ⟨t,congrArg Subtype.val ht⟩

omit [NeZero n] in
theorem powerBlockHom_projection (h : N) :
    coveredLeviBlockProjection B σ (φ h) = blockCoverProjection B κ H c h.val := by
  apply B.leviEmbedding_injective F
  rw [leviEmbedding_coveredLeviBlockProjection]
  rfl

omit [NeZero n] in
include hn hτ hskew in
/-- The power projection from tuples of block covers into the covered Levi. -/
theorem ambient_isKPLeviPowerMap :
    IsKPLeviPowerMap B n (coveredLeviBlockProjection B σ) φ := by
  refine ⟨coveredLeviBlockProjection_surjective σ B,powerBlockHom_range B hA κ H c σ m hB,?_⟩
  intro z hz h
  have hh : φ h ∈ M := (blockCoverPowerProjection B n hA κ H c σ m hB h).property
  have hpow := (mem_blockPowerQuotientMap_ker_iff B n (coveredLeviBlockProjection B σ (φ h))).mp hh
  let l (x : leviPreimage B σ) : (blockLeviCocycle B κ H c).Extension :=
    ⟨x.val.left / m.cochain (coveredLeviBlockProjection B σ x),coveredLeviBlockProjection B σ x⟩
  have hl (x : leviPreimage B σ) : m.toMonoidHom (l x) = x.val :=
    toMonoidHom_coveredLeviBlockProjection B c κ H σ m x
  have hcomm : Commute (l (φ h)) (l z) := Subgroup.mem_centralizer_iff.mp
    (blockCenterPreimage_le_centralizer H c B κ hτ hskew n hn hA
      (show l z ∈ blockCenterPreimage H c B κ from hz)) _ (fun i _ => hpow i)
  apply Subtype.ext
  change z.val * (φ h).val = (φ h).val * z.val
  rw [← hl z,← hl (φ h)]
  exact (hcomm.symm.map m.toMonoidHom).eq

end Covers
end Langlands.KazhdanPatterson
