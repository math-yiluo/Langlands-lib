import Langlands.Endoscopy.Classification.LocalPrincipalOrdinaryRayProof
import Langlands.Endoscopy.Classification.LocalPrincipalRationalChamberProof
import Langlands.Endoscopy.Classification.OrderedPartition
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.Group.GL.WeightRayProof
import Langlands.Group.GL.PowerChamberProof

/-! # Uniform matrix chambers and principal levels for ordered cuts -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.Classification.LocalGroup.Cut
open GeneralLinear HarmonicAnalysis MeasureTheory PrincipalCuts
universe u g

variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)

theorem weight_near_one : {m | C.weight m = 1} ∈ 𝓝 (1 : C.M) := by
  let := C.na
  let := C.lc
  have h := HaarModulus.isOpen_ker_closedInverseHalfCharacter C.U C.closedU C.M
    C.decomp.levi_le_normalizer
  refine mem_of_superset (h.mem_nhds (Subgroup.one_mem _)) ?_
  intro m hm
  exact congrArg Units.val (MonoidHom.mem_ker.mp hm)

private theorem transport_level {b : Subgroup.center C.M} {f : SchwartzBruhat C.M}
    {ι : C.M →* H.toSubgroup} {N : Subgroup H.toSubgroup}
    (hi : ι = C.M.subtype) (hu : N = C.U) (R : Jacquet.DeepLevel ι N C.weight b f) :
    ∃ T : C.Level b f, T.K = R.K := by
  subst ι N
  exact ⟨R, rfl⟩

open SimultaneousTransfer ValuativeRel
open private RadicalMatrices.stable_subgroup from
  Langlands.Endoscopy.Classification.LocalPrincipalRationalChamberProof
open private Descent.chart_ad from
  Langlands.Endoscopy.Classification.LocalPrincipalBlockChamber
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Fixed point realization of the cut, with a strictly decreasing weight
on its blocks. The indicated scalar is required to have an ambient preimage. -/
structure PowerData where
  n : ℕ
  B : BlockShape n
  ρ : H.toSubgroup →ₜ* GeneralLinear n F
  σ : GeneralLinear n F →* GeneralLinear n F
  blocks : C.descent.FixedBlocks B ρ σ
  π : Fˣ
  small : valuation F π.val < 1
  w : Fin B.length → ℤ
  order : StrictAnti w
  image : B.blockScalar F (fun i => π ^ (2 * w i)) ∈ ρ.toMonoidHom.range
  right : (measure L H).IsMulRightInvariant
  rightM : C.dm.IsMulRightInvariant

namespace PowerData
variable {C F} (R : C.PowerData F)

abbrev scalar := R.B.blockScalar F (fun i => R.π ^ (2 * R.w i))

omit [IsNonarchimedeanLocalField F] in
theorem ordered (i j : Fin R.B.length) (h : i < j) :
    valuation F ((R.π ^ (2 * R.w i) : Fˣ) : F) < valuation F ((R.π ^ (2 * R.w j) : Fˣ) : F) := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀]
  exact zpow_right_strictAnti₀ (Iwasawa.valuation_pos _ R.π) R.small (by have := R.order h; omega)

local notation "realization" => Descent.ordinaryRay C.descent R.B R.ρ R.σ R.blocks
  (fun i => R.π ^ (2 * R.w i)) R.image R.ordered

/-- The unique central preimage of the block scalar, independent of tests and levels. -/
def central : Subgroup.center C.M := (realization).choose

theorem central_image : R.ρ R.central.val.val = R.scalar := by
  have h := (realization).choose_spec.1
  change R.ρ (C.chart.i R.central.val) = R.scalar at h
  rw [C.inclusion] at h
  exact h

theorem central_mem_identity (h : ∃ g : H.toSubgroup, g.val ∈ L.identity ∧ R.ρ g = R.scalar) :
    R.central.val ∈ C.leviGroup.identity := by
  obtain ⟨g,hg,he⟩ := h
  change R.central.val.val.val ∈ L.identity
  rw [R.blocks.embedding.injective (R.central_image.trans he.symm)]
  exact hg

/-- Two separating scales for each pair of blocks. The test uses the entire
acting subgroup, including every component it contains. -/
def chamber (k : ℕ) : Set C.M :=
  {m | R.B.PowerChamber (fun i _ => (R.π ^ k) ^ (1 - 2 * R.w i)) (R.ρ m.val) ∧
       R.B.PowerChamber (fun _ j => (R.π ^ k) ^ (-1 - 2 * R.w j)) (R.ρ m.val)}

omit [IsNonarchimedeanLocalField F] in
private theorem diagonal (m : C.M) : R.ρ m.val ∈ R.B.leviSubgroup F :=
  (R.blocks.levi _).mp ⟨m,C.inclusion m⟩

theorem absorbs (S : Set C.M) (hS : IsCompact S) : ∀ᶠ k : ℕ in atTop,
    ∀ m ∈ S, R.central.val ^ k * m ∈ R.chamber k := by
  let := LocalGalois.localNormedField F
  have hπ : ‖(R.π : F)‖ < 1 := by
    rw [← norm_one (α := F), lt_iff_not_ge, LocalGalois.localNormedField_le, map_one]
    exact not_le.mpr R.small
  have he := (BlockShape.weightRay.{u,u} R.B R.w R.π).2 hπ R.order
    ((fun m : C.M => R.ρ m.val) '' S) (hS.image (R.ρ.continuous.comp continuous_subtype_val))
    (by rintro _ ⟨m,_,rfl⟩; exact R.diagonal m)
  filter_upwards [he] with k hk m hm
  have h := hk _ ⟨m,hm,rfl⟩
  simp only [chamber, Set.mem_ofPred_eq, Subgroup.coe_mul, Subgroup.coe_pow, map_mul,
    map_pow, R.central_image]
  exact h

theorem transporter {k : ℕ} {m l : C.M} (hm : m ∈ R.chamber k) (hl : l ∈ R.chamber k)
    (g : H.toSubgroup) (he : g⁻¹ * m.val * g = l.val) : g ∈ C.M := by
  have h : m.val * g = g * l.val := by rw [← he, ← mul_assoc, mul_inv_cancel_left]
  have hy := ((BlockShape.powerChamber R.B _).1 _ hm.1).2.1 _ hl.1 (R.ρ g)
    (by rw [← map_mul, ← map_mul, h])
  obtain ⟨u,hu⟩ := (R.blocks.levi g).mpr hy
  change C.chart.i u = g at hu
  rw [C.inclusion] at hu
  exact hu ▸ u.property

private theorem contracts {k : ℕ} {m : C.M} (hm : m ∈ R.chamber k) :
    C.descent.Contracts m ∧ C.chart.du.IsMulRightInvariant ∧
      C.chart.Jacobian m (C.chart.root m ^ 2)⁻¹ := by
  let := C.lc
  let := C.na
  let := C.sc
  let : LocallyCompactSpace C.chart.U := C.chart.closed.locallyCompactSpace
  have ht (u : C.chart.U) : Tendsto (fun n : ℕ => (C.chart.adU m)^[n] u) atTop (𝓝 1) := by
    rw [IsEmbedding.subtypeVal.tendsto_nhds_iff, R.blocks.embedding.isEmbedding.tendsto_nhds_iff]
    have hp (n : ℕ) : R.ρ ((C.chart.adU m)^[n] u).val =
        R.ρ m.val ^ n * R.ρ u.val * (R.ρ m.val ^ n)⁻¹ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have ha : (C.chart.adU m ((C.chart.adU m)^[n] u)).val =
            C.chart.i m * ((C.chart.adU m)^[n] u).val * (C.chart.i m)⁻¹ :=
          Descent.chart_ad (P := C.descent) m _
        rw [ha, C.inclusion, map_mul, map_mul, map_inv, ih, pow_succ', mul_inv_rev]
        simp only [mul_assoc]
    change Tendsto (fun n : ℕ => R.ρ ((C.chart.adU m)^[n] u).val) atTop (𝓝 (R.ρ 1))
    simp only [hp,map_one]
    exact ((BlockShape.powerChamber R.B _).1 _ hm.1).2.2 _ ((R.blocks.radical _).mp u.property)
  obtain ⟨V,hV,hv,he⟩ := RadicalMatrices.stable_subgroup (C.chart.adU m) 1 one_pos
    (by simpa using ht)
  exact ⟨⟨V,hV,hv,he⟩,ParabolicChart.contractingJacobian C.chart m V hV hv ht⟩

theorem descent (k : ℕ) : C.descent.Chamber (R.chamber k) := by
  refine ⟨fun _ hx => (R.contracts hx).1,?_⟩
  rintro m hm l hl ⟨g,_,hg⟩
  let y : H.toSubgroup := g
  change y⁻¹ * C.chart.i m * y = C.chart.i l at hg
  rw [C.inclusion,C.inclusion] at hg
  exact ⟨⟨y,R.transporter hm hl y hg⟩,trivial,Subtype.ext hg⟩

theorem jacobian {k : ℕ} {m : C.M} (hm : m ∈ R.chamber k) :
    C.chart.du.IsMulRightInvariant ∧ C.chart.Jacobian m (C.chart.root m ^ 2)⁻¹ :=
  (R.contracts hm).2

/-- At all sufficiently deep principal levels for a given test one obtains
a compatible Jacquet level. The chamber at power `k` is independent of the
test, its level, and the point where it is evaluated. -/
theorem levels (f : SchwartzBruhat C.M) : ∀ᶠ j : ℕ in atTop,
    ∃ T : C.Level R.central f,
      (∀ u, u ∈ T.K ↔ R.ρ u ∈ rankPrincipalLevel F R.n j) ∧
      IsCompact {m : C.M | m.val ∈ T.K} ∧ (∀ u ∈ T.K, u.val ∈ L.identity) ∧
      ∀ᶠ k : ℕ in atTop, C.descent.OnRay T.K f (R.central.val ^ k) (R.chamber k) ∧
        ∀ m, f m ≠ 0 → C.StrictCoset T.K (R.central.val ^ k) m := by
  have hV : {u : H.toSubgroup | u.val ∈ L.identity} ∈ 𝓝 1 :=
    (L.identity.isOpen.preimage continuous_subtype_val).mem_nhds L.identity.one_mem
  rw [R.blocks.embedding.isInducing.nhds_eq_comap, map_one, mem_comap] at hV
  obtain ⟨V,hV,hsub⟩ := hV
  obtain ⟨d,_,hd⟩ := exists_pos_rankPrincipalLevel_subset F R.n hV
  filter_upwards [(realization).choose_spec.2 C.weight C.weight_near_one f,
    eventually_ge_atTop d] with j hj hdj
  obtain ⟨A,hK,hcomp,_,hray⟩ := hj
  have hi : C.chart.i.toMonoidHom = C.M.subtype := MonoidHom.ext C.inclusion
  obtain ⟨T,hT⟩ := C.transport_level hi C.radical A
  refine ⟨T,?_⟩
  rw [hT]
  refine ⟨hK,?_,fun u hu => hsub (hd (rankPrincipalLevel_antitone F R.n hdj ((hK u).mp hu))),?_⟩
  · have he : {m : C.M | m.val ∈ A.K} = (A.preimage : Set C.M) := by
      ext m
      change m.val ∈ A.K ↔ C.chart.i m ∈ A.K
      rw [C.inclusion]
    exact he.symm ▸ hcomp
  filter_upwards [hray (tsupport f) f.hasCompactSupport (fun _ hx => subset_tsupport f hx),
    R.absorbs (tsupport f) f.hasCompactSupport] with k hk hmem
  refine ⟨⟨R.descent k, fun m hm => ⟨(hk.1.2 m hm).1,fun l hl => ?_⟩⟩,
    fun m hm => ⟨R.right,R.rightM,(hk.1.2 m hm).1⟩⟩
  obtain ⟨⟨a,ha,he⟩,hr⟩ := (hk.1.2 m hm).2 l hl
  exact ⟨he ▸ hmem a ha,hr⟩

end PowerData
end Langlands.Endoscopy.Classification.LocalGroup.Cut
