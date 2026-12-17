import Langlands.Global.HermitianSplitMultiplier
import Langlands.Global.HermitianOrderFactor

/-! # Suborders with even symmetric parts and equality of multiplier images -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Module Set Filter Topology
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel
open RationalLattice AdelicGroupPoints

local notation "V" => FinitePlace ℚ
local notation "Af" => FiniteAdeles ℚ

/-- Projecting off successively larger finite sets gives scalars tending to zero. -/
theorem tendsto_one_sub_framePlaceProjector :
    Tendsto (fun S : Finset V => 1 - framePlaceProjector S) atTop (𝓝 0) := by
  let F := integralFiniteAdelesProductEquiv ℚ
  let f : Finset V → integralFiniteAdeles ℚ := fun S =>
    ⟨1 - framePlaceProjector S, (integralFiniteAdeles ℚ).sub_mem
      (integralFiniteAdeles ℚ).one_mem (framePlaceProjector_integral S)⟩
  have ht : Tendsto (fun S => F.symm (f S)) atTop (𝓝 (F.symm 0)) := by
    apply tendsto_pi_nhds.mpr
    intro v
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun S => finiteEvaluation v (1 - framePlaceProjector S)) atTop (𝓝 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_finset_mem_atTop v] with S hv
    rw [map_sub,_root_.map_one,framePlaceProjector_eval,ite_eq_left hv,sub_self]
  have hf : Tendsto f atTop (𝓝 0) := by
    have hF : Continuous F := continuous_integralFiniteAdelesProductEquiv ℚ
    simpa only [Function.comp_def,RingEquiv.apply_symm_apply] using
      (hF.tendsto (F.symm 0)).comp ht
  exact (continuous_subtype_val.tendsto (0 : integralFiniteAdeles ℚ)).comp hf

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  {σ τ : AlgebraInvolution ℚ B} {Λ Γ Γ' : Subring B} {a : Bˣ} {M : ℕ}
local notation "Bf" => Af ⊗[ℚ] B
local notation "T" => τ.baseChange Af
local notation "j" => (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : ContinuousSMul Af Bf := IsModuleTopology.toContinuousSMul Af Bf
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : T2Space Bf :=
  (coordinateEquiv Af (Module.finBasis ℚ B)).toHomeomorph.isEmbedding.t2Space

private theorem order_compact_open (hΛ : σ.IsStableOrder Λ) :
    IsCompact (finiteAdelicOrder Λ : Set Bf) ∧ IsOpen (finiteAdelicOrder Λ : Set Bf) := by
  have he : (adelicFrameOrder Λ 1 : Set Bf) = (finiteAdelicOrder Λ : Set Bf) := by
    ext z
    simp only [SetLike.mem_coe,adelicFrameOrder,mem_frameScaledOrder,one_smul,exists_eq_right]
  rw [← he]
  exact adelicFrameOrder_compact_open hΛ one_ne_zero

private theorem eventually_project_compact {X : Type} [AddCommMonoid X] [Module Af X]
    [TopologicalSpace X] [ContinuousSMul Af X] {K U : Set X} (hk : IsCompact K)
    (hu : IsOpen U) (hz : (0 : X) ∈ U) :
    ∀ᶠ S : Finset V in atTop, ∀ z ∈ K, (1 - framePlaceProjector S) • z ∈ U := by
  let f : Af × X → X := fun p => p.1 • p.2
  have ho := hu.preimage (show Continuous f from continuous_fst.smul continuous_snd)
  have hi : ({0} : Set Af) ×ˢ K ⊆ f ⁻¹' U := by
    rintro ⟨r,z⟩ ⟨hr,_⟩
    change r = 0 at hr
    change r • z ∈ U
    rwa [hr,zero_smul]
  obtain ⟨u,v,hu',_,h₀,hv,h⟩ := generalized_tube_lemma isCompact_singleton hk ho hi
  filter_upwards [tendsto_one_sub_framePlaceProjector.eventually
    (hu'.mem_nhds (h₀ (mem_singleton 0)))] with S hS
  exact fun z hmem => h (show (1-framePlaceProjector S,z) ∈ u ×ˢ v from ⟨hS,hv hmem⟩)

/-- Any two full stable orders admit the indicated inclusion away from a finite set. -/
theorem eventually_project_order (hΛ : σ.IsStableOrder Λ) (hΓ : τ.IsStableOrder Γ) :
    ∀ᶠ S : Finset V in atTop, ∀ z ∈ finiteAdelicOrder Λ,
      (1 - framePlaceProjector S) • z ∈ finiteAdelicOrder Γ := by
  exact eventually_project_compact (order_compact_open hΛ).1 (order_compact_open hΓ).2
    (finiteAdelicOrder Γ).zero_mem

/-- A stable suborder for an adjoint involution having even symmetric parts
in a fixed ambient order. -/
structure IsFrameSuborder (τ : AlgebraInvolution ℚ B) (Λ Γ : Subring B) : Prop where
  stable : τ.IsStableOrder Γ
  le : Γ ≤ Λ
  even : ∀ x ∈ Γ, ∃ y ∈ Λ, y + y = x + τ x

omit [Module.Finite ℚ B] in
theorem IsEvenFrameLattice.suborder (h : IsEvenFrameLattice τ (weightedFrameLattice a.val Λ M))
    (hΛ : σ.IsStableOrder Λ) (hm : 0 < M) (hi : M • (↑a⁻¹ : B) ∈ Λ) :
    IsFrameSuborder τ Λ h.order := by
  have hw := weightedFrameLattice_le hi (dvd_refl M)
  have hl := h.order_le hw
  refine ⟨stable_frameSplitOrder hΛ a h hm hi,hl,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := h.skew_part_mem hx
  refine ⟨x-y,Λ.sub_mem (hl hx) (hw hy),?_⟩
  rw [show x-y+(x-y) = x+x-(y+y) by abel,he]
  abel

theorem IsFrameSuborder.completed_even (h : IsFrameSuborder τ Λ Γ) (hΛ : σ.IsStableOrder Λ)
    (z : Bf) (hz : z ∈ finiteAdelicOrder Γ) : z + T z ∈ adelicFrameOrder Λ 2 := by
  have hT : Continuous T := IsModuleTopology.continuous_of_linearMap (T).linear
  have hc := (adelicFrameOrder_compact_open hΛ (by decide : (2:ℕ) ≠ 0)).1.isClosed.preimage
    (continuous_id.add hT)
  change z ∈ closure (j '' (Γ : Set B)) at hz
  refine closure_minimal ?_ hc hz
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := h.even x hx
  change j x + j (τ x) ∈ adelicFrameOrder Λ 2
  refine mem_frameScaledOrder.mpr ⟨j y,(diagonal_mem_frameOrder_iff hΛ _).mpr hy,?_⟩
  rw [two_nsmul,← _root_.map_add, he, _root_.map_add]

private theorem completed_le (hle : Γ ≤ Λ) : finiteAdelicOrder Γ ≤ finiteAdelicOrder Λ := by
  apply Subring.topologicalClosure_mono
  exact Set.image_mono hle

/-- A twist and the original involution give the same congruence multiplier
images on sufficiently divisible levels for any such pair of suborders. -/
theorem IsFrameSuborder.multiplier_eq [IsSimpleRing B] (h : IsFrameSuborder τ Λ Γ)
    (h' : IsFrameSuborder σ Λ Γ') (hΛ : σ.IsStableOrder Λ) (hσ : σ.IsSecondKind)
    (ht : IsFrameAdjoint σ a.val τ) (ha : σ a.val = a.val) :
    ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, N ≠ 0 → L ∣ N →
      frameMultiplierLevel τ Γ N = frameMultiplierLevel σ Γ' N := by
  obtain ⟨S₀,h₀⟩ := exists_integralFrameFactor σ hσ a ha Λ hΛ.fg hΛ.span
  obtain ⟨S,hS,h₁,h₂⟩ := ((eventually_finset_atTop_subset S₀).and
    ((eventually_project_order hΛ h.stable).and (eventually_project_order hΛ h'.stable))).exists
  obtain ⟨w,hw⟩ := h₀ S hS
  have hc := (ht.baseChange Af).conjugacyOn w hw.factor
  refine ⟨2*framePlaceModulus S,mul_pos (by decide) (framePlaceModulus_pos S),?_⟩
  intro N hn hd
  apply Set.Subset.antisymm
  · refine frameMultiplierLevel_subset hΛ h.stable h'.stable h.le (h.completed_even hΛ) hc ?_ hn hd
    intro z hz
    apply h₂
    exact (finiteAdelicOrder Λ).mul_mem ((finiteAdelicOrder Λ).mul_mem hw.integral
      (completed_le h.le hz)) hw.integralInv
  · refine frameMultiplierLevel_subset hΛ h'.stable h.stable h'.le (h'.completed_even hΛ) hc.symm ?_ hn hd
    intro z hz
    apply h₁
    exact (finiteAdelicOrder Λ).mul_mem ((finiteAdelicOrder Λ).mul_mem hw.integralInv
      (completed_le h'.le hz)) hw.integral

end Langlands.Global.WeilSiegel
