import Langlands.Covering.KazhdanPatterson.KPRefinedPowerLength
import Langlands.Covering.KazhdanPatterson.BlockCoverPowerCoordinates
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact

/-! # The power comparison for a coarse metaplectic tensor product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open Representation
open scoped commutatorElement

universe u

attribute [local instance] trivialCoefficientAction

set_option quotPrecheck false

variable {F : Type u} [Field F] {r n : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "hexp" => (fun a : rootsOfUnity n F => Subtype.ext a.property)

section ScalarTwist

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

private def coverScalarTwist (s : ℕ) (μ : Fˣ) : ((G) s).Extension →* ℂˣ :=
  (ε.val.comp (H (μ ^ ((s : ℤ) * (2 * c + 1) - 1)))).comp
    (determinant.comp (projection ((G) s)))

private theorem coverScalarTwist_apply (s : ℕ) (μ : Fˣ) (x : ((G) s).Extension) :
    coverScalarTwist K H c ε s μ x =
      ε.val (H μ (determinant x.right) ^ ((s : ℤ) * (2 * c + 1) - 1)) := by
  change ε.val (H (μ ^ _) (determinant x.right)) = _
  rw [map_zpow, MonoidHom.zpow_apply]

variable (hn : (n : F) ≠ 0)
  (hG : ∀ (s : ℕ) (t v : Fin s → Fˣ),
    (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
      torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)

include hn hG hskew in
private def equiv_twist_coverScalarTwist (s : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ ((G) s).Extension V)
    (hρ : ∀ a v, ρ (inl ((G) s) a) v = (ε.val a : ℂ) • v) (μ : Fˣ) :
    ρ.Equiv (Langlands.twist (coverScalarTwist K H c ε s μ) ρ) := by
  let z := sectionMap ((G) s) (scalar μ)
  refine Clifford.equivTwistOfConj ρ z _ fun x => ?_
  have h := commutator_scalar_lift H c ((G) s) (hG s) hskew n hn hexp μ z x rfl
  have hz : z * x * z⁻¹ = inl ((G) s)
      (H μ (determinant x.right) ^ ((s : ℤ) * (2 * c + 1) - 1)) * x := by
    rw [← h, commutatorElement_def, inv_mul_cancel_right]
  rw [hz, map_mul, coverScalarTwist_apply]
  exact LinearMap.ext fun v => hρ _ (ρ x v)

include hn hG hskew in
private theorem coverScalarTwist_eq_one_of_mem_center (s : ℕ) (μ : Fˣ)
    (x : ((G) s).Extension) (hx : x ∈ Subgroup.center ((G) s).Extension) :
    coverScalarTwist K H c ε s μ x = 1 := by
  let z := sectionMap ((G) s) (scalar μ)
  have h := commutator_scalar_lift H c ((G) s) (hG s) hskew n hn hexp μ z x rfl
  have hzx : ⁅z, x⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp hx z)
  rw [hzx, ← map_one (inl ((G) s))] at h
  rw [coverScalarTwist_apply,
    (NormalizedTwoCocycle.Extension.inl_injective ((G) s) h.symm), map_one]

include hn hG hskew hrad in
private theorem mem_center_sup_of_coverScalarTwist_eq_one (s : ℕ) (hs : 0 < s)
    (x : ((G) s).Extension) (hx : ∀ μ, coverScalarTwist K H c ε s μ x = 1) :
    x ∈ Subgroup.center ((G) s).Extension ⊔ determinantPowerPreimage ((G) s) n := by
  let d := determinant x.right
  let b := d ^ (2 * c + 1)
  let e := (s : ℤ) * (2 * c + 1) - 1
  have hd : ∃ t : Fˣ, t ^ n = d ^ e := (hrad _).mp fun μ => by
    have h := hx μ
    rw [coverScalarTwist_apply, map_eq_one_iff _ ε.property, ← map_zpow] at h
    rw [hskew μ (d ^ e), h, inv_one]
  obtain ⟨t, ht⟩ := hd
  let z := sectionMap ((G) s) (scalar b)
  have hz : z ∈ Subgroup.center ((G) s).Extension := by
    apply (cover_mem_center_iff_scalar_power ((G) s) H c (hG s) hs hskew n hn hexp hrad z).mpr
    refine ⟨b, rfl, t ^ (2 * c + 1), ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht]
    dsimp only [b, e]
    rw [← zpow_mul, ← zpow_mul]
    congr 1
    ring
  have hq : z⁻¹ * x ∈ determinantPowerPreimage ((G) s) n := by
    refine (mem_determinantPowerSubgroup n s _).mpr ⟨t⁻¹, ?_⟩
    change (t⁻¹) ^ n = determinant ((scalar b)⁻¹ * x.right)
    rw [inv_pow, ht, map_mul, map_inv, determinant_scalar_eq_pow]
    change (d ^ e)⁻¹ = (b ^ s)⁻¹ * d
    rw [← zpow_natCast b s, ← zpow_mul, zpow_sub_one, mul_comm (2 * c + 1) (s : ℤ),
      mul_inv_rev, inv_inv, mul_comm]
  exact mul_inv_cancel_left z x ▸ Subgroup.mul_mem_sup hz hq

end ScalarTwist

variable (B : BlockShape r)

local notation "κ" => fun i => K (B.size i)
local notation "Γ" => ∀ i : Fin B.length, ((G) (B.size i)).Extension
local notation "N̂" => blockCoverPowerSubgroup B n κ H c
local notation "Ẑ" => Subgroup.pi Set.univ fun i => Subgroup.center ((G) (B.size i)).Extension
local notation "L" => leviPreimage B ((G) r)
local notation "N₀" => coveredLeviPowerSubgroup B n ((G) r)
local notation "Z" => coveredLeviAmbientCenter B ((G) r)

variable (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)

/-- The determinant-power tuples map to the covered coarse Levi by block assembly. -/
def coarseLeviPowerMap : N̂ →* L :=
  (N₀).subtype.comp (blockCoverPowerProjection B n hexp κ H c ((G) r) m hB)

theorem coarseLeviPowerMap_apply (q : N̂) :
    coarseLeviPowerMap K H c B m hB q = blockCoverLift B κ H c ((G) r) m q.val := rfl

/-- The image of the power tuples is the covered determinant-power subgroup. -/
theorem range_coarseLeviPowerMap : (coarseLeviPowerMap K H c B m hB).range = N₀ := by
  apply le_antisymm
  · rintro _ ⟨q, rfl⟩
    exact (blockCoverPowerProjection B n hexp κ H c ((G) r) m hB q).property
  · intro l hl
    obtain ⟨q, hq⟩ := blockCoverPowerProjection_surjective B n hexp κ H c ((G) r) m hB ⟨l, hl⟩
    exact ⟨q, congrArg Subtype.val hq⟩

private theorem exists_blockCoverLift_inv_mul_mem_center (l : L) :
    ∃ w : Γ, (blockCoverLift B κ H c ((G) r) m w)⁻¹ * l ∈ Z := by
  obtain ⟨g, hg⟩ := l.property
  let w : Γ := fun i => sectionMap ((G) (B.size i)) (g i)
  refine ⟨w, ?_⟩
  have hp : projection ((G) r) (blockCoverLift B κ H c ((G) r) m w : ((G) r).Extension) =
      projection ((G) r) (l : ((G) r).Extension) := hg
  have hk : (((blockCoverLift B κ H c ((G) r) m w)⁻¹ * l : L) : ((G) r).Extension) ∈
      (projection ((G) r)).ker := by
    rw [MonoidHom.mem_ker, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hp, inv_mul_cancel]
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
  obtain ⟨a, ha⟩ := hk
  exact Subgroup.mem_subgroupOf.mpr (ha ▸ ((G) r).inl_mem_center a)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (hn : (n : F) ≠ 0) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (hG : ∀ (s : ℕ) (t v : Fin s → Fˣ),
    (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
      torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
  (π : ∀ i : Fin B.length, letI := (D (B.size i)).topology
    GenuineSmoothRep.{u, u, u} (inl ((K (B.size i)).pointwiseMul (determinantTwist H c))) ε)

local notation "ρ" => letI := fun i => (D (B.size i)).topology;
  FiniteTensor.external (fun i => (π i).obj.representation)

set_option maxHeartbeats 900000 in
include hn hG hskew hrad in
/-- Under the torus law and radical hypotheses, the external product of genuine block
representations is invariant under twists trivial on the central and determinant-power tuples. -/
theorem nonempty_equiv_twist_blockExternal (χ : Γ →* ℂˣ) (hχ : Ẑ ⊔ N̂ ≤ χ.ker) :
    Nonempty ((ρ).Equiv (Langlands.twist χ (ρ))) := by
  classical
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  have : (N̂).FiniteIndex := blockCoverPowerSubgroup_finiteIndex B n κ H c hn
  have : ((Ẑ) ⊔ N̂).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have hcomm := commutator_mem_blockCoverPowerSubgroup B K H c
  have : ((Ẑ) ⊔ N̂).Normal :=
    CommutatorTwistModel.normal_of_commutator_mem _ fun x y => Subgroup.mem_sup_right (hcomm x y)
  let ψ : (Fin B.length → Fˣ) →* (Γ) →* ℂˣ :=
    { toFun := fun μ => BaseChange.piProductCharacter
        (fun i => coverScalarTwist K H c ε (B.size i) (μ i))
      map_one' := by ext x; simp [BaseChange.piProductCharacter_apply, coverScalarTwist]
      map_mul' := fun μ ν => by
        ext x
        simp [BaseChange.piProductCharacter_apply, coverScalarTwist, mul_zpow, Finset.prod_mul_distrib] }
  have hψ (μ : Fin B.length → Fˣ) (x : Γ) :
      ψ μ x = ∏ i, coverScalarTwist K H c ε (B.size i) (μ i) (x i) :=
    BaseChange.piProductCharacter_apply _ _
  have hker (μ : Fin B.length → Fˣ) : Ẑ ⊔ N̂ ≤ (ψ μ).ker := sup_le
    (fun z hz => by
      rw [MonoidHom.mem_ker, hψ]
      exact Finset.prod_eq_one fun i _ => coverScalarTwist_eq_one_of_mem_center K H c ε
        hn hG hskew (B.size i) (μ i) (z i) (hz i (Set.mem_univ i)))
    (fun q hq => by
      rw [MonoidHom.mem_ker, hψ]
      apply Finset.prod_eq_one
      intro i _
      obtain ⟨a, ha⟩ := (mem_blockCoverPowerSubgroup_iff B n κ H c q).mp hq i
      change a ^ n = determinant (q i).right at ha
      have he : H (μ i) a ^ n = 1 := Subtype.ext (H (μ i) a).property
      rw [coverScalarTwist_apply, ← ha, map_pow, he, one_zpow, map_one])
  have hsep (x : Γ) (hx : ∀ μ, ψ μ x = 1) : x ∈ Ẑ ⊔ N̂ := by
    have hx' (i : Fin B.length) : x i ∈ Subgroup.center ((G) (B.size i)).Extension ⊔
        determinantPowerPreimage ((G) (B.size i)) n := by
      apply mem_center_sup_of_coverScalarTwist_eq_one K H c ε hn hG hskew hrad _ (B.positive i)
      intro ν
      have h := hx (Pi.mulSingle i ν)
      rw [hψ, Finset.prod_eq_single i (fun j _ hj => by
        simp [Pi.mulSingle_eq_of_ne hj, coverScalarTwist]) (fun h => absurd (Finset.mem_univ i) h),
        Pi.mulSingle_eq_same] at h
      exact h
    have (i : Fin B.length) : (determinantPowerPreimage ((G) (B.size i)) n).Normal := by
      unfold determinantPowerPreimage determinantPowerSubgroup
      infer_instance
    choose z hz q hq hprod using fun i => Subgroup.mem_sup_of_normal_right.mp (hx' i)
    have hz' : z ∈ Ẑ := fun i _ => hz i
    have hq' : q ∈ N̂ := (mem_blockCoverPowerSubgroup_iff B n κ H c _).mpr hq
    rw [← show z * q = x from funext hprod]
    exact Subgroup.mul_mem_sup hz' hq'
  have htw (μ : Fin B.length → Fˣ) : Nonempty ((ρ).Equiv (Langlands.twist (ψ μ) (ρ))) := by
    let E := FiniteTensorFiltration.externalCongr (fun i =>
      equiv_twist_coverScalarTwist K H c ε hn hG hskew (B.size i) (π i).obj.representation
        (π i).property (μ i))
    refine ⟨Representation.Equiv.mk E.toLinearEquiv fun x => ?_⟩
    have he := DFunLike.congr_fun (BaseChange.twist_external_piProductCharacter
      (fun i => coverScalarTwist K H c ε (B.size i) (μ i))
      (fun i => (π i).obj.representation)) x
    have hi := E.isIntertwining' x
    rw [← he] at hi
    exact hi
  exact Clifford.nonempty_equiv_twist_of_separating (N̂) (ρ) (Ẑ)
    hcomm ψ hker hsep htw χ hχ

variable (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
  (τ : letI := (D r).topology
    GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B
      ((K r).pointwiseMul (determinantTwist H c))) ε)

local notation "φ" => coarseLeviPowerMap K H c B m hB
local notation "ωZ" => coveredLeviCenterCharacter B ((G) r) ω
local notation "τ₀" => letI := (D r).topology; τ.obj.representation

set_option maxHeartbeats 2500000 in
include hn hG hskew hrad in
/-- The pullback of a metaplectic tensor product to the power tuples becomes isomorphic to the
restricted external product after taking the indicated finite powers. -/
theorem exists_piRepresentation_equiv_coarseLeviPowerMap (hr : 0 < r)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hτ : IsGenuineMetaplecticTensorProduct B n ((G) r) hn (D r) ε κ H c m hexp
      (fun i => D (B.size i)) hB π ω τ) :
    ∃ k : ℕ, 0 < k ∧ k * k = (Z ⊔ N₀).index * (Ẑ ⊔ N̂).index ∧
      Nonempty ((Clifford.piRepresentation fun _ : Fin k => (τ₀).comp φ).Equiv
        (Clifford.piRepresentation fun _ : Fin (Z ⊔ N₀).index => (ρ).comp (N̂).subtype)) := by
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let : TopologicalSpace ((G) r).Extension := (D r).topology
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have hZ := coveredLeviAmbientCenter_le_center B ((G) r)
  have hτω (z : Z) (v : τ.obj) : τ₀ z v = (ωZ z : ℂ) • v :=
    hτ.2.1 (coveredLeviAmbientCenterEquiv B ((G) r) z) v
  have hπd (i : Fin B.length) : Module.rank ℂ ((π i).obj) ≤ Cardinal.aleph0 :=
    localSplit_rank_le_aleph0 ((G) (B.size i)) (D (B.size i)) _ (π i).obj.isSmooth (hπ i)
  have hρirr : (ρ).IsIrreducible := FiniteTensor.isIrreducible_external _ fun i f =>
    (countableDimensionalSchur _ (hπd i) (hπ i) f).exists
  have hschur := Clifford.finiteDimensional_finrank_end_le_one (ρ) fun f =>
    (countableDimensionalSchur _ (FiniteTensor.rank_piTensorProduct_le_aleph0 hπd) hρirr f).exists
  have := hschur.1
  choose ωᵢ hωᵢ using fun i => exists_centralCharacter_of_irreducible_localCover
    ((G) (B.size i)) (D (B.size i)) (π i).obj (hπ i)
  let ωprod : (Ẑ) →* ℂˣ := (BaseChange.piProductCharacter ωᵢ).comp (FiniteTensor.productSubgroupCoordinates _)
  have hωprod (z : Ẑ) (v : PiTensorProduct ℂ fun i => (π i).obj) : (ρ) z v = (ωprod z : ℂ) • v := by
    rw [external_apply_eq_prod_smul _ (z : Γ) (fun i => (ωᵢ i ⟨z.val i, z.property i (Set.mem_univ i)⟩ : ℂ))
      (fun i w => hωᵢ i ⟨z.val i, z.property i (Set.mem_univ i)⟩ w) v]
    simp [ωprod, BaseChange.piProductCharacter_apply, FiniteTensor.productSubgroupCoordinates]
  have hN := range_coarseLeviPowerMap K H c B m hB
  have : (N̂).FiniteIndex := blockCoverPowerSubgroup_finiteIndex B n κ H c hn
  have : (N₀).FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B n ((G) r) hn
  have : (Z ⊔ (φ).range).FiniteIndex := Subgroup.finiteIndex_of_le (hN.ge.trans le_sup_right)
  have : ((Ẑ) ⊔ N̂).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have hcomm (x y : L) : x * y * x⁻¹ * y⁻¹ ∈ Z ⊔ (φ).range :=
    Subgroup.mem_sup_right (hN.ge (commutatorElement_mem_coveredLeviPowerSubgroup B n ((G) r) x y))
  have hpcomm := commutator_mem_blockCoverPowerSubgroup B K H c
  have : (Z ⊔ (φ).range).Normal := CommutatorTwistModel.normal_of_commutator_mem _ hcomm
  have : ((Ẑ) ⊔ N̂).Normal :=
    CommutatorTwistModel.normal_of_commutator_mem _ fun x y => Subgroup.mem_sup_right (hpcomm x y)
  have hspec := Clifford.finiteDimensional_finrank_restriction_end_eq_index (N̂) (ρ) (Ẑ)
    hpcomm ωprod hωprod (nonempty_equiv_twist_blockExternal K H c B hn ε D hG hskew hrad π)
    (Clifford.finrank_intertwiningMap_self_of_isIrreducible hρirr)
  have := hspec.1
  obtain ⟨f, v₀, hv₀⟩ := hτ.2.2
  let T : IntertwiningMap ((ρ).comp (N̂).subtype) ((τ₀).comp φ) := {
    toLinearMap := (SmoothRep.hom f).toLinearMap
    isIntertwining' := fun q => by
      let y := blockCoverPowerCoordinates B n κ H c q
      let p := localAmbientPowerPresentation B n κ H c ((G) r) m hexp hB
      have ht := (SmoothRep.hom f).isIntertwining' (coveredLeviPowerEquiv B n ((G) r) (p.projection y))
      rw [coveredLeviBlockPowerTensor_apply B n ((G) r) hn (D r) ε κ H c m hexp
        (fun i => D (B.size i)) hB π y] at ht
      exact ht }
  let v₁ : PiTensorProduct ℂ fun i => (π i).obj := v₀
  have hTv : T v₁ ≠ 0 := hv₀
  have hT : T ≠ 0 := fun h => hTv (by rw [h]; rfl)
  have hcompat (q : N̂) (hq : φ q ∈ Z) (v : PiTensorProduct ℂ fun i => (π i).obj) :
      (ρ) q v = (ωZ ⟨φ q, hq⟩ : ℂ) • v := by
    let z : Ẑ := ⟨q.val, fun i _ => mem_center_of_blockCoverLift_mem_center B n κ H c ((G) r) m
      hexp q.val q.property (Subgroup.mem_subgroupOf.mp hq) i⟩
    have he : T ((ρ) z v₁) = τ₀ (φ q) (T v₁) := LinearMap.congr_fun (T.isIntertwining' q) v₁
    have ha : (ωprod z : ℂ) • T v₁ = (ωZ ⟨φ q, hq⟩ : ℂ) • T v₁ := by
      calc
        _ = T ((ρ) z v₁) := ((congrArg T (hωprod z v₁)).trans (map_smul T _ v₁)).symm
        _ = _ := he.trans (hτω ⟨φ q, hq⟩ (T v₁))
    exact (hωprod z v).trans (congrArg (· • v) (smul_left_injective ℂ hTv ha))
  have hC : Clifford.CentralDescentCompatible Z φ ωZ ((ρ).comp (N̂).subtype) := by
    refine ⟨?_, hcompat⟩
    intro q hq
    rw [MonoidHom.mem_ker] at hq ⊢
    apply Units.ext
    apply LinearMap.ext
    intro v
    change (ρ) q v = v
    have hz : φ q ∈ Z := hq.symm ▸ (Z).one_mem
    have he : (⟨φ q, hz⟩ : Z) = 1 := Subtype.ext hq
    simpa only [he, map_one, Units.val_one, one_smul] using hcompat q hz v
  have htw (χ : L →* ℂˣ) (hχ : Z ⊔ (φ).range ≤ χ.ker) :
      Nonempty ((τ₀).Equiv (Langlands.twist χ (τ₀))) :=
    nonempty_equiv_twist_of_le_ker B K H c hn ε m hr hG hskew hrad (τ₀) τ.property χ
      ((sup_le_sup_left hN.ge _).trans hχ)
  let lift := blockCoverLift B κ H c ((G) r) m
  have hlift (w : Γ) (q : N̂) : lift w * φ q * (lift w)⁻¹ =
      φ ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem inferInstance _ q.property w⟩ :=
    blockCoverLift_conj B n κ H c ((G) r) m hexp w q.val q.property
  have hgen := exists_blockCoverLift_inv_mul_mem_center K H c B m
  have hdesc := Clifford.exists_piRepresentation_equiv_comp_of_descent (H := Γ) Z φ (ρ)
    hZ ωZ lift hlift hgen hC.ker_le hC.compat
    (FiniteIndexRestriction.isSemisimpleRepresentation_comp (ρ) (N̂) hρirr)
    (FiniteIndexRestriction.finite_asModule (ρ) (N̂) hρirr) (τ₀) hτ.1
    (fun _ _ _ σ hσ hσω T' hT' => Clifford.exists_intertwining_of_comp_ne_zero (H := Γ)
      Z φ hZ ωZ (ρ) lift hlift hgen hρirr hC hcomm (τ₀) hτω htw σ hσ hσω T hT T' hT')
  obtain ⟨k, ⟨E⟩⟩ := hdesc
  have hc : 0 < (Z ⊔ (φ).range).index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hk : 0 < k := by
    by_contra! h
    have hzero : k = 0 := by omega
    obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero (ρ) hρirr
    have heq : E.symm (fun _ => v) = 0 := funext fun i => (Fin.elim0 (hzero ▸ i))
    have heq' := E.apply_symm_apply (fun _ => v)
    rw [heq, map_zero] at heq'
    exact hv (congrFun heq' ⟨0, hc⟩).symm
  have hd := Clifford.finiteDimensional_finrank_end_of_piEquiv hk E
  have := hd.1
  have ht := Clifford.finrank_comp_intertwiningMap_self Z φ hZ ωZ hcomm (τ₀) hτ.1 hτω htw
  have hkk := hd.2
  rw [ht, hspec.2] at hkk
  have hsq : k * k = (Z ⊔ (φ).range).index * (Ẑ ⊔ N̂).index := by
    apply Nat.eq_of_mul_eq_mul_left hc
    calc (Z ⊔ (φ).range).index * (k * k) = k * k * (Z ⊔ (φ).range).index := by ring
      _ = _ := hkk
      _ = _ := by ring
  rw [hN] at hsq E
  exact ⟨k, hk, hsq, ⟨E⟩⟩

end Langlands.KazhdanPatterson
