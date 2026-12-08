import Langlands.Global.FiniteAdelicLatticeClosure
import Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement

/-! # Completion of the intersection of a lattice and a rational subspace -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Global Module

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : T2Space Af := t2Space_finiteAdeles ℚ

omit [Module.Finite ℚ B] in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_lattice_projection (L : Submodule ℤ B) [Submodule.IsLattice ℚ L]
    (W : Submodule ℚ B) :
    ∃ p : B →ₗ[ℚ] B, L.map (p.restrictScalars ℤ) = L ⊓ W.restrictScalars ℤ ∧
      p.range = W ∧ ∀ z : Bf, W.mkQ.baseChange Af z = 0 → p.baseChange Af z = z := by
  let q := W.mkQ
  let N := L.map (q.restrictScalars ℤ)
  let : Submodule.IsLattice ℚ N := ⟨(Submodule.IsLattice.fg (A := ℚ) (M := L)).map _, by
    change Submodule.span ℚ (q '' (L : Set B)) = ⊤
    rw [← Submodule.map_span, Submodule.IsLattice.span_eq_top (M := L), Submodule.map_top]
    exact LinearMap.range_eq_top.mpr W.mkQ_surjective⟩
  let b := Module.finBasis ℤ N
  let c := b.extendOfIsLattice ℚ
  have hlift (i : Fin (Module.finrank ℤ N)) :
      ∃ a : B, a ∈ L ∧ q a = (b i : B ⧸ W) := (b i).property
  choose a ha hqa using hlift
  let s := c.constr ℚ a
  have hs (i : Fin (Module.finrank ℤ N)) : s (c i) = a i := c.constr_basis ℚ a i
  have hsc (i : Fin (Module.finrank ℤ N)) : s ((b i : N) : B ⧸ W) = a i := by
    simpa only [c, Basis.extendOfIsLattice_apply] using hs i
  have hqs : q.comp s = LinearMap.id := by
    apply c.ext
    intro i
    change q (s (c i)) = c i
    rw [hs, hqa]
    exact (Basis.extendOfIsLattice_apply ℚ b i).symm
  have hsL (x : N) : s (x : B ⧸ W) ∈ L := by
    have he : s (x : B ⧸ W) = ∑ i, b.repr x i • a i := by
      calc
        _ = s ((∑ i, b.repr x i • b i : N) : B ⧸ W) :=
          congrArg (fun y : N => s (y : B ⧸ W)) (b.sum_repr x).symm
        _ = _ := by simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_zsmul, hsc]
    rw [he]
    exact Submodule.sum_mem _ fun i _ => L.smul_mem _ (ha i)
  let p : B →ₗ[ℚ] B := LinearMap.id - s.comp q
  have hp (x : B) : p x ∈ W := by
    rw [← W.ker_mkQ, LinearMap.mem_ker]
    change q (x - s (q x)) = 0
    have hx : q (s (q x)) = q x := DFunLike.congr_fun hqs (q x)
    rw [_root_.map_sub, hx, sub_self]
  have hpfix {x : B} (hx : x ∈ W) : p x = x := by
    have hqx : q x = 0 := (LinearMap.mem_ker.mp (W.ker_mkQ.symm ▸ hx))
    change x - s (q x) = x
    rw [hqx, map_zero, sub_zero]
  refine ⟨p, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hN : q y ∈ N := ⟨y, hy, rfl⟩
      exact ⟨L.sub_mem hy (hsL ⟨q y, hN⟩), hp y⟩
    · rintro ⟨hx, hxW⟩
      exact ⟨x, hx, hpfix hxW⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact hp y
    · intro hx
      exact ⟨x, hpfix hx⟩
  · intro z hz
    change (LinearMap.id - s.comp q).baseChange Af z = z
    change q.baseChange Af z = 0 at hz
    simp only [LinearMap.baseChange_sub, LinearMap.baseChange_id, LinearMap.baseChange_comp,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hz, map_zero, sub_zero]

omit [Module.Finite ℚ B] in
/-- Intersecting a full integral lattice with a rational subspace produces a
finitely generated lattice spanning that subspace. -/
theorem inf_restrictScalars_fg_span (L : Submodule ℤ B) [Submodule.IsLattice ℚ L]
    (W : Submodule ℚ B) :
    (L ⊓ W.restrictScalars ℤ).FG ∧ Submodule.span ℚ (↑(L ⊓ W.restrictScalars ℤ) : Set B) = W := by
  obtain ⟨p, hpL, hp, _⟩ := exists_lattice_projection L W
  rw [← hpL]
  refine ⟨(Submodule.IsLattice.fg (A := ℚ) (M := L)).map _, ?_⟩
  change Submodule.span ℚ (p '' (L : Set B)) = W
  rw [← Submodule.map_span, Submodule.IsLattice.span_eq_top (M := L), Submodule.map_top, hp]

/-- Completion of a lattice intersected with a rational subspace is the intersection
of the completed lattice with the kernel of the base-changed quotient map. -/
theorem finiteAdelicClosure_inf_restrictScalars (L : Submodule ℤ B) [Submodule.IsLattice ℚ L]
    (W : Submodule ℚ B) :
    finiteAdelicClosure (↑(L ⊓ W.restrictScalars ℤ) : Set B) =
      finiteAdelicClosure (L : Set B) ∩ {z | W.mkQ.baseChange Af z = 0} := by
  obtain ⟨p, hpL, hp, hpfix⟩ := exists_lattice_projection L W
  let Q := Af ⊗[ℚ] (B ⧸ W)
  let : TopologicalSpace Q := moduleTopology Af Q
  let : ContinuousAdd Q := IsModuleTopology.toContinuousAdd Af Q
  let : ContinuousSMul Af Q := IsModuleTopology.toContinuousSMul Af Q
  let e := ((Module.finBasis ℚ (B ⧸ W)).baseChange Af).equivFun
  let : T2Space Q := T2Space.of_injective_continuous e.injective
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
  change closure ((fun x : B => (1 : Af) ⊗ₜ[ℚ] x) '' ↑(L ⊓ W.restrictScalars ℤ)) =
    closure ((fun x : B => (1 : Af) ⊗ₜ[ℚ] x) '' (L : Set B)) ∩
      {z | W.mkQ.baseChange Af z = 0}
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.subset_inter
      (closure_mono (Set.image_mono fun x hx => hx.1)) ?_
    apply closure_minimal ?_ (isClosed_singleton.preimage
      (IsModuleTopology.continuous_of_linearMap (W.mkQ.baseChange Af)))
    rintro z ⟨x, hx, rfl⟩
    have hxW : W.mkQ x = 0 := LinearMap.mem_ker.mp (W.ker_mkQ.symm ▸ hx.2)
    change W.mkQ.baseChange Af ((1 : Af) ⊗ₜ[ℚ] x) = 0
    rw [LinearMap.baseChange_tmul, hxW, TensorProduct.tmul_zero]
  · rintro z ⟨hzL, hzW⟩
    let : ContinuousAdd Bf := IsModuleTopology.toContinuousAdd Af Bf
    let : ContinuousSMul Af Bf := IsModuleTopology.toContinuousSMul Af Bf
    have hm : Set.MapsTo (p.baseChange Af)
        ((fun x : B => (1 : Af) ⊗ₜ[ℚ] x) '' (L : Set B))
        ((fun x : B => (1 : Af) ⊗ₜ[ℚ] x) '' ↑(L ⊓ W.restrictScalars ℤ)) := by
      rintro x ⟨y, hy, rfl⟩
      refine ⟨p y, ?_, rfl⟩
      rw [← hpL]
      exact ⟨y, hy, rfl⟩
    have h := (hm.closure (IsModuleTopology.continuous_of_linearMap (p.baseChange Af))) hzL
    rwa [hpfix z hzW] at h

end Langlands.Shimura.AlgebraInvolution
