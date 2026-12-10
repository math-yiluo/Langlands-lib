import Langlands.Covering.KazhdanPatterson.KPRationalPowerCenterOpen
import Langlands.Covering.KazhdanPatterson.KPStarCharacterExistence
import Langlands.Topology.ComplexCharacterExtension

/-! # Extending continuous characters to the second realization -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Filter Set NumberField Langlands.Global _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

local notation "T" => kpAdelicTorusPreimage D
local notation "M" => kpPowerCenterPreimage D c
local notation "S" => kpRationalPowerCenterSubgroup D c σ

private theorem isInducing_subgroupInclusion {G : Type*} [Group G] [TopologicalSpace G]
    {P Q : Subgroup G} (h : P ≤ Q) : IsInducing (Subgroup.inclusion h) :=
  (IsInducing.subtypeVal.of_comp_iff (g := fun a : Q => (a : G))).mp IsInducing.subtypeVal

/-- The power-center preimage as an open subgroup of its rational enlargement. -/
def kpOpenPowerCenterInRationalProduct (hζ : (primitiveRoots n K).Nonempty)
    (hcent : ∀ m ∈ M, ∀ x ∈ T, m * x = x * m) :
    letI := D.adelicTopology
    OpenSubgroup S :=
  letI := D.adelicTopology
  ⟨kpPowerCenterInRationalProduct D c σ,
    isOpen_kpPowerCenterPreimage_subgroupOf D c σ hσ hOpen hπ hζ hcent⟩

include hσ hOpen hπ in
/-- A rational extension of a continuous power-center character is continuous. -/
theorem continuous_kpRationalExtension (hζ : (primitiveRoots n K).Nonempty)
    (hcent : ∀ m ∈ M, ∀ x ∈ T, m * x = x * m)
    {ω : M →* ℂˣ} {ω₀ : S →* ℂˣ} (hω₀ : IsKPRationalExtension D c σ ω ω₀)
    (hω : letI := D.adelicTopology; Continuous ω) :
    letI := D.adelicTopology
    Continuous ω₀ := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let N := kpOpenPowerCenterInRationalProduct D c σ hσ hOpen hπ hζ hcent
  apply Langlands.Topology.continuous_monoidHom_of_open_subgroup N.toSubgroup N.isOpen ω₀
  let j : N.toSubgroup → M := fun m => ⟨(m : S).val, m.2⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact (hω.comp hj).congr fun m => (hω₀.1 (j m)).symm

set_option maxHeartbeats 400000 in
include hσ hOpen hπ in
/-- Extend a continuous rational character to the restricted product of local
maximal abelian subgroups containing the power-center preimage. -/
theorem exists_isKPStarCharacter_of_continuous_rationalExtension
    {ω : M →* ℂˣ} {ω₀ : S →* ℂˣ} (hω₀ : IsKPRationalExtension D c σ ω ω₀)
    (hω₀c : letI := D.adelicTopology; Continuous ω₀)
    {H : ∀ v, Subgroup (D.localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D H)
    (hc : M ≤ kpAdelicLocalProduct D H) :
    ∃ ω' : kpAdelicLocalProduct D H →* ℂˣ,
      IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let Hs := kpAdelicLocalProduct D H
  let : CommGroup Hs := { (inferInstance : Group Hs) with
    mul_comm := fun a b => Subtype.ext (kpAdelicLocalProduct_commute D H hH.2.1 a.2 b.2) }
  have hHT : Hs ≤ T := kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H hH.1
  have hST : S ≤ T := kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ
  let iT : Hs →* T := Subgroup.inclusion hHT
  let iS : S →* T := Subgroup.inclusion hST
  have hiT : IsInducing iT := isInducing_subgroupInclusion hHT
  have hiS : IsInducing iS := isInducing_subgroupInclusion hST
  have hχnear : {s : S | ‖(ω₀ s : ℂ) - 1‖ < 1 / 2} ∈ 𝓝 (1 : S) := by
    have h := (Units.continuous_val.comp hω₀c).continuousAt (x := (1 : S))
    have hball : Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 ((ω₀ 1 : ℂ)) := by
      rw [map_one, Units.val_one]
      exact Metric.ball_mem_nhds _ (by norm_num)
    simpa only [Metric.ball, dist_eq_norm, preimage_ofPred_eq, Function.comp_apply] using
      h.preimage_mem_nhds hball
  rw [hiS.nhds_eq_comap, Filter.mem_comap] at hχnear
  obtain ⟨U, hU, hUχ⟩ := hχnear
  rw [map_one] at hU
  obtain ⟨L, hLU, _, N, hN, hNsmall⟩ := kpAdelicTorus_small D hOpen c hπ U hU
  have hSL (s : S) (hs : iS s ∈ L) : ω₀ s = 1 := by
    apply Units.ext
    rw [Units.val_one]
    refine complex_eq_one_of_forall_norm_pow_sub_one_le (ε := 1 / 2) (by norm_num) fun k => ?_
    have hk : iS (s ^ k) ∈ L := by rw [map_pow]; exact L.pow_mem hs k
    have h : ‖(ω₀ (s ^ k) : ℂ) - 1‖ < 1 / 2 := hUχ (hLU hk)
    simpa only [map_pow, Units.val_pow_eq_pow_val] using h.le
  let P : Subgroup Hs := (S).subgroupOf Hs
  let Lh : Subgroup Hs := L.comap iT
  let toS : P →* S := (Hs.subtype.comp P.subtype).codRestrict S fun s => s.2
  let f : P × Lh →ₜ* Hs :=
    ⟨(mulMonoidHom (α := Hs)).comp (P.subtype.prodMap Lh.subtype),
      (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)⟩
  let χ : P × Lh →ₜ* ℂˣ :=
    ⟨(ω₀.comp toS).comp (MonoidHom.fst P Lh),
      hω₀c.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        |>.comp continuous_fst)⟩
  have hf : IsOpenMap f := by
    apply (IsTopologicalGroup.isOpenMap_iff_nhds_one (f := f)).mpr
    intro W hW
    have hpre : f ⁻¹' W ∈ 𝓝 ((1 : P), (1 : Lh)) := hW
    obtain ⟨B, hB, C, hC, hBC⟩ := mem_nhds_prod_iff.mp hpre
    have hP : IsInducing (iT.comp P.subtype) := hiT.comp IsInducing.subtypeVal
    have hLh : IsInducing (iT.comp Lh.subtype) := hiT.comp IsInducing.subtypeVal
    rw [hP.nhds_eq_comap, Filter.mem_comap] at hB
    rw [hLh.nhds_eq_comap, Filter.mem_comap] at hC
    obtain ⟨B', hB', hBB'⟩ := hB
    obtain ⟨C', hC', hCC'⟩ := hC
    rw [map_one] at hB' hC'
    obtain ⟨V, hV, hVB⟩ := exists_nhds_split_inv hB'
    obtain ⟨L', hL', hL'arch, N', hN', hN'small⟩ :=
      kpAdelicTorus_small D hOpen c hπ (V ∩ (C' ∩ N))
        (inter_mem hV (inter_mem hC' hN))
    apply mem_of_superset (hiT.continuous.continuousAt.preimage_mem_nhds
      (show V ∩ N' ∈ 𝓝 (iT 1) by rw [map_one]; exact inter_mem hV hN'))
    intro y hy
    have hy' : iT y ∈ V ∩ N' := hy
    obtain ⟨_, a, ha, l, hl, hyal⟩ := hN'small (iT y) hy'.2
    have hlV := hL' hl
    have hlL := (hNsmall l hlV.2.2).1 (hL'arch l hl)
    have hyal' : (y : D.cocycle.Extension) = (a : D.cocycle.Extension) * l :=
      congrArg Subtype.val hyal
    have hlH : (l : D.cocycle.Extension) ∈ Hs := by
      rw [show (l : D.cocycle.Extension) = (a : D.cocycle.Extension)⁻¹ * y by
        rw [hyal', inv_mul_cancel_left]]
      exact Hs.mul_mem (Hs.inv_mem (hc ha)) y.2
    let s : P := ⟨⟨a, hc ha⟩, Subgroup.mem_sup_right ha⟩
    let t : Lh := ⟨⟨l, hlH⟩, hlL⟩
    have haB : a ∈ B' := by
      have h := hVB _ hy'.1 _ hlV.1
      rwa [hyal, mul_div_cancel_right] at h
    have hst : (s, t) ∈ B ×ˢ C := ⟨hBB' haB, hCC' hlV.2.1⟩
    have h := hBC hst
    change f (s, t) ∈ W at h
    rwa [show f (s, t) = y from Subtype.ext hyal'.symm] at h
  have hker : f.toMonoidHom.ker ≤ χ.toMonoidHom.ker := by
    rintro ⟨s, t⟩ h
    change (s : Hs) * (t : Hs) = 1 at h
    change ω₀ (toS s) = 1
    apply hSL
    change iT (s : Hs) ∈ L
    rw [eq_inv_of_mul_eq_one_left h, map_inv]
    exact L.inv_mem t.2
  obtain ⟨ψ, hψ⟩ := Langlands.Topology.exists_continuous_complex_character_of_open_map f hf χ hker
  have hψS (s : P) : ψ (s : Hs) = ω₀ (toS s) := by
    have h := DFunLike.congr_fun hψ (s, (1 : Lh))
    change ψ ((s : Hs) * ((1 : Lh) : Hs)) = ω₀ (toS s) at h
    simpa only [Subgroup.coe_one, mul_one] using h
  refine ⟨ψ.toMonoidHom, ψ.continuous, fun m => ?_, fun t h ht => ?_⟩
  · exact (hψS ⟨⟨m, hc m.2⟩, Subgroup.mem_sup_right m.2⟩).trans (hω₀.1 m)
  · have hs : (h : D.cocycle.Extension) ∈ S :=
      ht ▸ Subgroup.mem_sup_left ⟨t, rfl⟩
    exact (hψS ⟨h, hs⟩).trans (hω₀.2 t _ ht)

end Langlands.KazhdanPatterson
