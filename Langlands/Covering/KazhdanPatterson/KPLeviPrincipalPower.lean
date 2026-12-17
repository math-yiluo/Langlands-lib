import Langlands.Covering.KazhdanPatterson.KPTraceIdeleKernel
import Langlands.Global.Arithmetic.SUnitIdelePowerQuotient
import Langlands.Global.Arithmetic.IdelePowerQuotientCover
import Langlands.Topology.OpenSubgroupPowerQuotient
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # An open idelic subgroup detecting principal powers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson
open Global Global.Arithmetic.IdeleSUnits Global.Arithmetic.IdelePowerQuotientCover
open Global.Arithmetic.SUnitIdeleTopology Global.Arithmetic.SUnitIdelePowerQuotient

universe u

/-- If the intersection with an open supplement is finitely generated and
that supplement has profinite power quotient, powers in the whole group
can be detected on the given subgroup by an open subgroup. -/
theorem exists_open_subgroup_inter_powers {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P H : Subgroup G) (n : ℕ)
    [T2Space (H ⧸ (powMonoidHom (α := H) n).range)]
    [CompactSpace (H ⧸ (powMonoidHom (α := H) n).range)]
    [TotallyDisconnectedSpace (H ⧸ (powMonoidHom (α := H) n).range)]
    (hH : IsOpen (H : Set G)) (hs : P ⊔ H = ⊤) (hf : (P.subgroupOf H).FG) (hn : 0 < n) :
    ∃ J : OpenSubgroup G, (∀ y : G, y ^ n ∈ J) ∧
      ∀ x : G, x ∈ P → x ∈ J → ∃ y : G, y ^ n = x := by
  let q := QuotientGroup.mk' (powMonoidHom (α := H) n).range
  let R := (P.subgroupOf H).map q
  have hR : (R : Set (H ⧸ (powMonoidHom (α := H) n).range)).Finite :=
    subgroupPowerClassImage_finite_of_fg P H n hf hn
  obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hR.sdiff (t := {1})).isClosed.isOpen_compl (by simp)
  let A := U.toOpenSubgroup.comap q QuotientGroup.continuous_mk
  have ha : IsOpen (A.toSubgroup.map H.subtype : Set G) :=
    hH.isOpenMap_subtype_val _ A.isOpen
  let D := (powMonoidHom (α := G) n).range
  let J := A.toSubgroup.map H.subtype ⊔ D
  refine ⟨⟨J,Subgroup.isOpen_mono le_sup_left ha⟩,fun y =>
    (show D ≤ J from le_sup_right) (show y ^ n ∈ D from ⟨y,rfl⟩), ?_⟩
  intro x hx hxJ
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Subgroup.mem_sup.mp (show x ∈ J from hxJ)
  obtain ⟨p,hp,b,hb,rfl⟩ := Subgroup.mem_sup.mp (show y ∈ P ⊔ H by rw [hs]; exact Subgroup.mem_top _)
  change a.val * (p * b) ^ n ∈ P at hx
  let z : H := a * (⟨b,hb⟩ : H) ^ n
  have hz : z ∈ P.subgroupOf H := by
    change a.val * b ^ n ∈ P
    rw [mul_pow,mul_comm (p ^ n),← mul_assoc] at hx
    exact (P.mul_mem_cancel_right (P.pow_mem hp n)).mp hx
  have hq : q z = q a := by
    have h1 : q ((⟨b,hb⟩ : H) ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
    rw [show z = a * (⟨b,hb⟩ : H) ^ n from rfl,map_mul,h1,mul_one]
  have h1 : q z = 1 := by
    by_contra hne
    exact hU (show q z ∈ U by rw [hq]; exact ha) ⟨⟨z,hz,rfl⟩,hne⟩
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff z).mp h1
  change w ^ n = z at hw
  refine ⟨w.val * p, ?_⟩
  change (w.val * p) ^ n = a.val * (p * b) ^ n
  rw [mul_pow,← Subgroup.coe_pow,hw,mul_pow,mul_comm (p ^ n),← mul_assoc]
  rfl

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

theorem exists_principalPowerLevel (hζ : (primitiveRoots n K).Nonempty) :
    ∃ J : OpenSubgroup (Ideles K), (∀ x : Ideles K, x ^ n ∈ J) ∧
      ∀ a : Kˣ, diagonalUnits K a ∈ J → ∃ b : Kˣ, b ^ n = a := by
  have h := sUnitIdeles_powerQuotient_profinite K (places K) n (NeZero.ne n)
  let := h.1
  let := h.2.1
  let := h.2.2
  obtain ⟨J,hp,hJ⟩ := exists_open_subgroup_inter_powers (principalIdeles K) (sUnitIdeles K (places K)) n
    (isOpen_sUnitIdeles K (places K)) (principal_sup K)
    (principal_intersection_fg K (places K)) (NeZero.pos n)
  refine ⟨J,hp,fun a ha => ?_⟩
  obtain ⟨x,hx⟩ := hJ _ ⟨a,rfl⟩ ha
  exact exists_pow_eq_of_idele_pow_eq_principal hζ hx

/-- An open subgroup containing the idelic powers and inducing exactly
rational powers on principal ideles. -/
def principalPowerLevel (hζ : (primitiveRoots n K).Nonempty) : OpenSubgroup (Ideles K) :=
  (exists_principalPowerLevel hζ).choose

theorem pow_mem_principalPowerLevel (hζ : (primitiveRoots n K).Nonempty) (x : Ideles K) :
    x ^ n ∈ principalPowerLevel hζ := (exists_principalPowerLevel hζ).choose_spec.1 x

theorem mem_principalPowerLevel_iff (hζ : (primitiveRoots n K).Nonempty) (a : Kˣ) :
    diagonalUnits K a ∈ principalPowerLevel hζ ↔ ∃ b : Kˣ, b ^ n = a := by
  refine ⟨(exists_principalPowerLevel hζ).choose_spec.2 a, ?_⟩
  rintro ⟨b,rfl⟩
  rw [map_pow]
  exact pow_mem_principalPowerLevel hζ _

end Langlands.KazhdanPatterson
