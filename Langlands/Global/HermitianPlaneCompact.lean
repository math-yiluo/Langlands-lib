import Langlands.Global.HermitianPlaneTransport
import Langlands.Global.HermitianPairingTopology
import Langlands.Global.HermitianPlaneProjection
import Langlands.Global.IntegralFiniteAdeles

/-! # Compact open plane congruence subgroups -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Langlands.Shimura Module NumberField Set Topology
open scoped TensorProduct
namespace Langlands.Global.WeilSiegel
local notation "Af" => FiniteAdeles ℚ
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ

/-- A compact additive subgroup lands in any open additive subgroup after
multiplication by a single positive integer. -/
theorem exists_plane_lattice_multiple {G : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (K H : AddSubgroup G) (hc : IsCompact (K : Set G))
    (ho : IsOpen (H : Set G)) : ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ K, n • x ∈ H := by
  let U := H.addSubgroupOf K
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : Finite (K ⧸ U) := U.quotient_finite_of_isOpen (ho.preimage continuous_subtype_val)
  refine ⟨Nat.card (K ⧸ U), Nat.card_pos.ne', fun x hx => ?_⟩
  change Nat.card (K ⧸ U) • (⟨x, hx⟩ : K) ∈ U
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
  exact card_nsmul_eq_zero'

section Pairing
variable {X D : Type} [AddCommGroup X] [Module (FiniteAdeles ℚ) X]
    [Module.Finite (FiniteAdeles ℚ) X] [Module.Free (FiniteAdeles ℚ) X]
    [TopologicalSpace X] [IsModuleTopology (FiniteAdeles ℚ) X]
    [IsTopologicalAddGroup X] (P : X → X → D)
local notation "E" => Module.End Af X
local notation "U" => pairingIsometries Af P
private local instance : TopologicalSpace E := moduleTopology Af E
private local instance : IsModuleTopology Af E := ⟨rfl⟩
private local instance : IsTopologicalRing E := IsModuleTopology.isTopologicalRing Af E
private local instance : T2Space E := by
  let b := (Free.chooseBasis Af E).equivFun
  let e : E ≃ₜ (Free.ChooseBasisIndex Af E → Af) :=
    ⟨b.toEquiv, IsModuleTopology.continuous_of_linearMap b.toLinearMap,
      IsModuleTopology.continuous_of_linearMap b.symm.toLinearMap⟩
  exact e.symm.t2Space

omit [IsTopologicalAddGroup X] [Module.Free (FiniteAdeles ℚ) X] in
theorem continuous_plane_evaluation : Continuous (fun y : U × X => y.1.val y.2) := by
  have he : Continuous (fun g : U => g.val.toLinearMap) :=
    Units.continuous_val.comp (isEmbedding_pairingIsometryGL Af P).continuous
  exact (IsModuleTopology.continuous_bilinear_of_finite_right (LinearMap.id (R := Af) (M := E))).comp
    ((he.comp continuous_fst).prodMk continuous_snd)

omit [Module.Finite (FiniteAdeles ℚ) X] [Module.Free (FiniteAdeles ℚ) X] in
private theorem bounded_plane_evaluation (S : Subgroup U) (L : AddSubgroup X)
    (hc : IsCompact (L : Set X)) (ho : IsOpen (L : Set X))
    (h : ∀ g ∈ S, MapsTo g.val L L) (x : X) : ∃ C : Set X, IsCompact C ∧ ∀ g ∈ S, g.val x ∈ C := by
  let l := (LinearMap.id (R := Af) (M := Af)).smulRight x
  let V := (integralFiniteAdeles ℚ).toAddSubgroup.map l.toAddMonoidHom
  have hv : IsCompact (V : Set X) := (isCompact_integralFiniteAdeles ℚ).image
    (IsModuleTopology.continuous_of_linearMap l)
  have hx : x ∈ V := ⟨1,(integralFiniteAdeles ℚ).one_mem,one_smul Af x⟩
  obtain ⟨n,hn,hm⟩ := exists_plane_lattice_multiple V L hv ho
  let a := algebraMap ℚ Af (n:ℚ)⁻¹
  have ha : a * (n : Af) = 1 := by
    unfold a
    rw [← map_natCast (algebraMap ℚ Af) n,← map_mul,inv_mul_cancel₀ (by exact_mod_cast hn),map_one]
  have : ContinuousSMul Af X := IsModuleTopology.toContinuousSMul Af X
  refine ⟨_,hc.image (continuous_const_smul a),fun g hg => ⟨_,h g hg (hm x hx),?_⟩⟩
  change a • g.val (n • x) = _
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul Af,smul_smul,ha,one_smul]

variable [TopologicalSpace D] [T2Space D]

theorem isCompact_pairing_of_lattice (hp : Continuous (Function.uncurry P)) (S : Subgroup U)
    (hs : IsOpen (S : Set U)) (L : AddSubgroup X) (hc : IsCompact (L : Set X))
    (ho : IsOpen (L : Set X)) (h : ∀ g ∈ S, MapsTo g.val L L) : IsCompact (S : Set U) := by
  let b := Free.chooseBasis Af X
  choose C hC hc' using bounded_plane_evaluation P S L hc ho h
  let F := b.constr (M' := X) Af
  have hf : Continuous F := IsModuleTopology.continuous_of_linearMap F.toLinearMap
  have hk : IsCompact (univ.pi (fun i => C (b i))) := isCompact_univ_pi fun _ => hC _
  have hm (g : U) (hg : g ∈ S) : g.val.toLinearMap ∈ F '' (univ.pi fun i => C (b i)) := by
    refine ⟨fun i => g.val (b i),fun i _ => hc' _ g hg,?_⟩
    apply b.ext
    intro i
    exact b.constr_basis Af _ i
  have he := Units.isClosedEmbedding_embedProduct.comp (isClosedEmbedding_pairingIsometryGL Af P hp)
  have hop : Continuous (MulOpposite.op : E → Eᵐᵒᵖ) := MulOpposite.opHomeomorph.continuous
  apply (he.isCompact_preimage ((hk.image hf).prod ((hk.image hf).image hop))).of_isClosed_subset
    (S.isClosed_of_isOpen hs)
  intro g hg
  exact ⟨hm g hg,_,hm g⁻¹ (S.inv_mem hg),rfl⟩
end Pairing

variable {D ι : Type} [Ring D] {c u : ι → D} {O : Subring D} {n : ℕ}
    {J : AddSubgroup (Option ι → Option ι → D)}
local notation "V" => ((ι → D) × D × D)
local notation "I" => frameScaledOrder O n

/-- Multiplication by the inverse diagonal on the first summand. -/
def planeWindowParam (u : ι → D) (v : V) : V := (fun i => u i * v.1 i,v.2)

variable [TopologicalSpace D] [IsTopologicalRing D] [Fintype ι]

omit [Fintype ι] in
theorem isCompact_planeWindow (hc : ∀ i, IsUnit (c i)) (hk : IsCompact (O : Set D)) :
    IsCompact (planeWindow c O) := by
  let f := planeWindowParam (fun i => (↑(hc i).unit⁻¹ : D))
  have hf : Continuous f := by unfold f planeWindowParam; fun_prop
  have he : planeWindow c O = f '' planeGrid ι O.toAddSubgroup := by
    ext v
    constructor
    · intro hv
      refine ⟨(fun i => c i * v.1 i,v.2),hv,?_⟩
      exact Prod.ext (funext fun i => by
        change (↑(hc i).unit⁻¹:D) * (c i * v.1 i) = _
        rw [← mul_assoc,show (↑(hc i).unit⁻¹:D) * c i = 1 from (hc i).unit.inv_val,one_mul]) rfl
    · rintro ⟨x,hx,rfl⟩
      refine ⟨fun i => ?_,hx.2⟩
      change c i * ((↑(hc i).unit⁻¹:D) * x.1 i) ∈ O
      rw [← mul_assoc,show c i * (↑(hc i).unit⁻¹:D) = 1 from (hc i).unit.val_inv,one_mul]
      exact hx.1 i
  rw [he]
  exact (isCompact_planeGrid ι hk).image hf

variable [Algebra (FiniteAdeles ℚ) D] [IsModuleTopology (FiniteAdeles ℚ) D]
    [Module.Finite (FiniteAdeles ℚ) D] [Module.Free (FiniteAdeles ℚ) D] [DecidableEq ι]
    {σ : AlgebraInvolution (FiniteAdeles ℚ) D}
local notation "Q" => extendedFramePair σ c
local notation "G" => pairingIsometries Af (extendedFramePair σ c)

omit [Module.Free (FiniteAdeles ℚ) D] in
theorem isOpen_hasPlaneCongruence (hc : ∀ i, IsUnit (c i)) (hk : IsCompact (O : Set D))
    (hi : IsOpen (I : Set D)) (hj : IsOpen (J : Set (Option ι → Option ι → D))) :
    IsOpen {g : G | HasPlaneCongruence u O n J g} := by
  have he : Continuous (fun x : G × V => planeMovement x.1 x.2) :=
    (continuous_plane_evaluation (Q)).sub continuous_snd
  have hb : Continuous (fun g : G => planeCongruenceBlock u g) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have h := (continuous_pairingIsometry_eval Af (Q) (planeTest u (Pi.single j 1))).sub
      (continuous_const (y := planeTest u (Pi.single j 1)))
    cases i with
    | none => exact h.snd.fst
    | some i => exact (continuous_apply i).comp h.fst
  refine IsOpen.inter ?_ (hj.preimage hb)
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  obtain ⟨A,B,hA,_,ha,hb',hab⟩ := generalized_tube_lemma (isCompact_singleton (x := g))
    (isCompact_planeWindow hc hk) ((isOpen_planeGrid ι hi).preimage he)
    (by rintro ⟨f,v⟩ ⟨rfl : f = g,hv⟩; exact hg hv)
  exact Filter.mem_of_superset (hA.mem_nhds (ha (mem_singleton g))) fun f hf v hv =>
    hab (a := (f,v)) ⟨hf,hb' hv⟩

namespace IsPlaneCongruenceLevel
variable (H : IsPlaneCongruenceLevel σ c u O n J)
include H

theorem isOpen_subgroup (hc : ∀ i, IsUnit (c i)) (hk : IsCompact (O : Set D))
    (hi : IsOpen (I : Set D)) (hj : IsOpen (J : Set (Option ι → Option ι → D))) :
    IsOpen (H.subgroup : Set G) := by
  have ho := isOpen_hasPlaneCongruence (σ := σ) (u := u) hc hk hi hj
  exact ho.inter (ho.preimage continuous_inv)

variable [T2Space D]

theorem isCompact_subgroup (hc : ∀ i, IsUnit (c i)) (hk : IsCompact (O : Set D))
    (hi : IsOpen (I : Set D)) (hj : IsOpen (J : Set (Option ι → Option ι → D)))
    (hk' : IsCompact (I : Set D)) : IsCompact (H.subgroup : Set G) := by
  have hp : Continuous (Function.uncurry (Q)) :=
    IsModuleTopology.continuous_bilinear_of_finite_left (extendedFrameBilinear σ c)
  exact isCompact_pairing_of_lattice (Q) hp _ (H.isOpen_subgroup hc hk hi hj) (planeGrid ι I)
    (isCompact_planeGrid ι hk') (isOpen_planeGrid ι hi) (fun _ hg _ hv => H.maps_grid hg hv)

omit [IsTopologicalRing D] [Module.Finite (FiniteAdeles ℚ) D] [Module.Free (FiniteAdeles ℚ) D] [T2Space D] in
theorem isCompact_orbit (hs : IsCompact (H.subgroup : Set G)) (b : D) : IsCompact (H.orbit b) :=
  hs.image (continuous_pairingIsometry_eval Af (Q) (planeLevelVector σ b))

end IsPlaneCongruenceLevel
end Langlands.Global.WeilSiegel
