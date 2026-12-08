import Langlands.Global.FiniteAdelicLatticeClosure
import Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement
import Langlands.Shimura.PEL.IntegralOrder

/-! # Finite adelic transport of orders and congruence sets -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution

open Module Global RationalLattice

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : T2Space Af := t2Space_finiteAdeles ℚ

private local instance : T2Space Bf :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  T2Space.of_injective_continuous e.injective
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)

private abbrev diagonal : B →ₐ[ℚ] Bf := Algebra.TensorProduct.includeRight

private abbrev orderLattice (Λ : Subring B) := Λ.toAddSubgroup.toIntSubmodule

omit [Module.Finite ℚ B] in
private theorem span_extend_finBasis {L : Submodule ℤ B} [Submodule.IsLattice ℚ L] :
    Submodule.span ℤ (Set.range ((Module.finBasis ℤ L).extendOfIsLattice ℚ)) = L := by
  let b := Module.finBasis ℤ L
  have hr : Set.range (b.extendOfIsLattice ℚ) = Set.range (L.subtype ∘ b) := by
    congr 1
    funext i
    exact Basis.extendOfIsLattice_apply ℚ b i
  rw [hr, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]

private theorem orderClosure_eq_basis (Λ : Subring B) [Submodule.IsLattice ℚ (orderLattice Λ)] :
    finiteAdelicClosure (Λ : Set B) =
      adelicIntegralSpan ((Module.finBasis ℤ (orderLattice Λ)).extendOfIsLattice ℚ) := by
  have h := closure_intSpan_diagonal ((Module.finBasis ℤ (orderLattice Λ)).extendOfIsLattice ℚ)
  rw [span_extend_finBasis] at h
  exact h

/-- Take rational points of the transported finite adelic completion of an order. -/
def transportedOrder (e : Bf ≃ₐ[Af] Bf) (Λ : Subring B) : Subring B :=
  (((Λ.map diagonal.toRingHom).topologicalClosure).map e.toRingHom).comap diagonal.toRingHom

theorem transportedOrder_lattice (e : Bf ≃ₐ[Af] Bf) (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    (transportedOrder e Λ).toAddSubgroup.FG ∧
      Submodule.span ℚ (transportedOrder e Λ : Set B) = ⊤ ∧
      finiteAdelicClosure (transportedOrder e Λ : Set B) =
        e '' finiteAdelicClosure (Λ : Set B) := by
  let L := orderLattice Λ
  let : Submodule.IsLattice ℚ L := ⟨(Submodule.fg_iff_addSubgroup_fg _).mpr hfg, hspan⟩
  let b := (Module.finBasis ℤ L).extendOfIsLattice ℚ
  obtain ⟨c, hc⟩ := exists_basis_adelicIntegralSpan_image b e.toLinearEquiv
  have he : e '' finiteAdelicClosure (Λ : Set B) = adelicIntegralSpan c := by
    rw [orderClosure_eq_basis]
    exact hc
  have hΛ : (orderLattice (transportedOrder e Λ) : Set B) =
      (Submodule.span ℤ (Set.range c) : Set B) := by
    ext x
    change (1 : Af) ⊗ₜ[ℚ] x ∈ e '' finiteAdelicClosure (Λ : Set B) ↔ _
    rw [he, diagonal_mem_adelicIntegralSpan_iff]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · apply (Submodule.fg_iff_addSubgroup_fg (orderLattice (transportedOrder e Λ))).mp
    rw [SetLike.coe_injective hΛ]
    exact Submodule.fg_span (Set.finite_range c)
  · change Submodule.span ℚ ((orderLattice (transportedOrder e Λ)) : Set B) = ⊤
    rw [hΛ]
    exact eq_top_iff.mpr (by rw [← c.span_eq]; exact Submodule.span_mono Submodule.subset_span)
  · change finiteAdelicClosure (orderLattice (transportedOrder e Λ) : Set B) = _
    rw [hΛ, he]
    exact closure_intSpan_diagonal c

theorem integralOrder_isStableOrder (σ : AlgebraInvolution ℚ B) :
    σ.IsStableOrder (PEL.integralOrder B σ).toSubring where
  stable := fun a ha => (PEL.involution_mem_integralOrder B σ a).mpr ha
  fg := (Submodule.fg_iff_addSubgroup_fg (PEL.integralOrder B σ).toSubmodule).mp
    (Submodule.IsLattice.fg (A := ℚ))
  span := Submodule.IsLattice.span_eq_top (A := ℚ) (M := (PEL.integralOrder B σ).toSubmodule)

private theorem isCompact_orderClosure (Λ : Subring B) [Submodule.IsLattice ℚ (orderLattice Λ)] :
    IsCompact (finiteAdelicClosure (Λ : Set B)) := by
  rw [orderClosure_eq_basis]
  exact (isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles ℚ).image
    (IsModuleTopology.continuous_of_linearMap _)

private theorem scaledClosure_eq (Λ : Subring B) [Submodule.IsLattice ℚ (orderLattice Λ)] (N : ℕ) :
    finiteAdelicClosure (scaledLattice Λ N : Set B) =
      (fun x : Bf => (N : Af) • x) '' finiteAdelicClosure (Λ : Set B) := by
  let F : Bf → Bf := fun x => (N : Af) • x
  let : ContinuousSMul Af Bf := IsModuleTopology.toContinuousSMul Af Bf
  have hF : Continuous F := (continuous_const : Continuous (fun _ : Bf => (N : Af))).smul continuous_id
  have himage : (fun x : B => (1 : Af) ⊗ₜ[ℚ] x) '' (scaledLattice Λ N : Set B) =
      F '' ((fun x : B => (1 : Af) ⊗ₜ[ℚ] x) '' (Λ : Set B)) := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨(1 : Af) ⊗ₜ[ℚ] a, ⟨a, ha, rfl⟩, by
        change (N : Af) • ((1 : Af) ⊗ₜ[ℚ] a) = (1 : Af) ⊗ₜ[ℚ] ((N : ℤ) • a)
        simp only [TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨(N : ℤ) • a, ⟨a, ha, rfl⟩, ?_⟩
      change (1 : Af) ⊗ₜ[ℚ] ((N : ℤ) • a) = (N : Af) • ((1 : Af) ⊗ₜ[ℚ] a)
      simp only [TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]
  change closure ((fun x : B => (1 : Af) ⊗ₜ[ℚ] x) '' (scaledLattice Λ N : Set B)) = _
  rw [himage]
  exact le_antisymm (closure_minimal (Set.image_mono subset_closure)
    ((isCompact_orderClosure Λ).image hF).isClosed) (image_closure_subset_closure_image hF)

theorem scaledClosure_transportedOrder (e : Bf ≃ₐ[Af] Bf) (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) (N : ℕ) :
    finiteAdelicClosure (scaledLattice (transportedOrder e Λ) N : Set B) =
      e '' finiteAdelicClosure (scaledLattice Λ N : Set B) := by
  let : Submodule.IsLattice ℚ (orderLattice Λ) :=
    ⟨(Submodule.fg_iff_addSubgroup_fg _).mpr hfg, hspan⟩
  obtain ⟨hg, hs, hc⟩ := transportedOrder_lattice e Λ hfg hspan
  let : Submodule.IsLattice ℚ (orderLattice (transportedOrder e Λ)) :=
    ⟨(Submodule.fg_iff_addSubgroup_fg _).mpr hg, hs⟩
  rw [scaledClosure_eq, scaledClosure_eq, hc, Set.image_image, Set.image_image]
  congr 1
  funext x
  exact (map_smul e (N : Af) x).symm

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the completed order carries its principal congruence set to
that of the rational transported order. -/
theorem congruencePoints_image_transportedOrder (σ σ' : AlgebraInvolution ℚ B)
    (e : Bf ≃ₐ[Af] Bf)
    (he : ∀ x, e (σ'.baseChange Af x) = σ.baseChange Af (e x))
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (N : ℕ) :
    (similitudesEquiv (σ'.baseChange Af) (σ.baseChange Af) e he :
      σ'.FiniteAdelicPoints → σ.FiniteAdelicPoints) '' σ'.congruencePoints Λ N =
      σ.congruencePoints (transportedOrder e Λ) N := by
  let f : σ'.FiniteAdelicPoints ≃* σ.FiniteAdelicPoints :=
    similitudesEquiv (σ'.baseChange Af) (σ.baseChange Af) e he
  have hmem (x : σ'.FiniteAdelicPoints) :
      f x ∈ σ.congruencePoints (transportedOrder e Λ) N ↔ x ∈ σ'.congruencePoints Λ N := by
    let a := (σ'.baseChange Af).underlyingUnit x
    change (e (a : Bf) - 1 ∈ finiteAdelicClosure (scaledLattice (transportedOrder e Λ) N : Set B) ∧
      e (a⁻¹ : Bfˣ) - 1 ∈ finiteAdelicClosure (scaledLattice (transportedOrder e Λ) N : Set B)) ↔
      ((a : Bf) - 1 ∈ finiteAdelicClosure (scaledLattice Λ N : Set B) ∧
        ((a⁻¹ : Bfˣ) : Bf) - 1 ∈ finiteAdelicClosure (scaledLattice Λ N : Set B))
    have hsub (y : Bf) : e y - 1 = e (y - 1) := by rw [_root_.map_sub, _root_.map_one]
    rw [scaledClosure_transportedOrder e Λ hfg hspan, hsub, hsub]
    simp only [e.injective.mem_set_image]
  ext z
  obtain ⟨x, rfl⟩ := f.surjective z
  change f x ∈ f '' σ'.congruencePoints Λ N ↔ f x ∈ σ.congruencePoints (transportedOrder e Λ) N
  rw [f.injective.mem_set_image, hmem]

end Langlands.Shimura.AlgebraInvolution
