import Langlands.Global.HermitianSplitCompletion
import Langlands.Global.SimilitudeCentralLieSplitting
import Langlands.Global.SimilitudeCongruenceLieLattice

/-! # Scalar and skew coordinates of the split order Lie lattice -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Module Set
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel
open RationalLattice AdelicGroupPoints

local notation "Af" => FiniteAdeles ℚ
local notation "Zf" => integralFiniteAdeles ℚ

/-- Additive scalar level in the finite adeles. -/
def frameScalarLevel (N : ℕ) : AddSubgroup Af := frameScaledOrder Zf N

variable {B : Type} [Ring B] [Algebra ℚ B] {σ τ : AlgebraInvolution ℚ B}
  {Λ : Subring B} {M N : ℕ}

section Scalars
variable [Module.Finite ℚ B] [Nontrivial B]
local notation "Bf" => Af ⊗[ℚ] B
local notation "O" => finiteAdelicOrder Λ
local notation "j" => (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf

theorem scalar_mem_adelicFrameOrder_iff (hΛ : σ.IsStableOrder Λ) (r : Af) (N : ℕ) :
    algebraMap Af Bf r ∈ adelicFrameOrder Λ N ↔ r ∈ frameScalarLevel N := by
  constructor
  · intro hr
    obtain ⟨b,hb⟩ := exists_order_basis_span Λ hΛ.fg hΛ.span
    obtain ⟨i⟩ := b.index_nonempty
    let c := b.baseChange Af
    have hi : c i ∈ O := by
      apply (mem_finiteAdelicOrder hb _).mpr
      intro k
      simp only [c,Basis.repr_self,Finsupp.single_apply]
      split <;> simp
    obtain ⟨x,hx,he⟩ := mem_frameScaledOrder.mp (mul_mem_frameScaledOrder hr hi)
    refine mem_frameScaledOrder.mpr ⟨c.repr x i,(mem_finiteAdelicOrder hb x).mp hx i,?_⟩
    have he' := congrArg (fun y => c.repr y i) he
    simpa only [← Algebra.smul_def,map_nsmul,Finsupp.smul_apply,map_smul,
      Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,mul_one] using he'
  · intro hr
    obtain ⟨y,hy,he⟩ := mem_frameScaledOrder.mp hr
    refine mem_frameScaledOrder.mpr ⟨y • (1 : Bf),integral_smul_mem_frameOrder hΛ hy (O).one_mem,?_⟩
    rw [Algebra.smul_def y,mul_one,← map_nsmul,he]

theorem exists_int_of_scalar_mem_frameOrder (hΛ : σ.IsStableOrder Λ) {q : ℚ}
    (hq : algebraMap ℚ B q ∈ Λ) : ∃ n : ℤ, (n : ℚ) = q := by
  have hx := (diagonal_mem_frameOrder_iff hΛ _).mpr hq
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ Af Bf] at hx
  have hy := (scalar_mem_adelicFrameOrder_iff hΛ (algebraMap ℚ Af q) 1).mp
    (mem_frameScaledOrder.mpr ⟨_,hx,one_smul _ _⟩)
  obtain ⟨r,hr,he⟩ := mem_frameScaledOrder.mp hy
  rw [one_smul] at he
  exact exists_intCast_eq_of_mem_integralFiniteAdeles (he ▸ hr)

end Scalars

/-- Integral skew elements, viewed in the rational skew space. -/
def frameSkewLattice (σ : AlgebraInvolution ℚ B) (Λ : Subring B) : Submodule ℤ σ.rationalSkew :=
  Λ.toAddSubgroup.toIntSubmodule.comap (σ.rationalSkew.subtype.restrictScalars ℤ)

theorem frameSkewLattice_isLattice (hΛ : σ.IsStableOrder Λ) :
    Submodule.IsLattice ℚ (frameSkewLattice σ Λ) := by
  let L := Λ.toAddSubgroup.toIntSubmodule
  let : Submodule.IsLattice ℚ L := ⟨(Submodule.fg_iff_addSubgroup_fg L).mpr hΛ.fg,hΛ.span⟩
  obtain ⟨hf,hs⟩ := inf_restrictScalars_fg_span L σ.rationalSkew
  have he : (frameSkewLattice σ Λ).map (σ.rationalSkew.subtype.restrictScalars ℤ) =
      L ⊓ σ.rationalSkew.restrictScalars ℤ := by
    ext x
    change (∃ y : σ.rationalSkew, (y : B) ∈ Λ ∧ (y : B) = x) ↔ x ∈ Λ ∧ x ∈ σ.rationalSkew
    exact ⟨fun ⟨y,hy,hy'⟩ => hy' ▸ ⟨hy,y.property⟩,fun ⟨h,k⟩ => ⟨⟨x,k⟩,h,rfl⟩⟩
  constructor
  · apply Submodule.fg_of_fg_map_injective
      (f := σ.rationalSkew.subtype.restrictScalars ℤ) Subtype.val_injective
    rwa [he]
  · apply Submodule.map_injective_of_injective σ.rationalSkew.injective_subtype
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype]
    rw [← he] at hs
    exact hs

private theorem cancel_frame_nsmul (hn : N ≠ 0) {x y : B} (he : N • x = N • y) : x = y := by
  simp only [← Nat.cast_smul_eq_nsmul ℚ] at he
  exact smul_right_injective (M := B) (Nat.cast_ne_zero.mpr hn : (N : ℚ) ≠ 0) he

private theorem cancel_double {x y : B} (h : x + x = y + y) : x = y :=
  cancel_frame_nsmul (N := 2) (by decide) (by simpa only [two_nsmul] using h)

private theorem skew_int_cast (τ : AlgebraInvolution ℚ B) (n : ℤ) : τ (n : B) = (n : B) := by
  simpa only [map_intCast] using τ.apply_algebraMap (n : ℚ)

namespace IsEvenFrameLattice

variable {W : AddSubgroup B}

theorem skew_mem_order (h : IsEvenFrameLattice τ W) {x : B}
    (hx : x ∈ W) (hx' : τ x = -x) : x ∈ h.order :=
  h.subset_order (mem_frameSplitLattice.mpr ⟨hx,x,hx,by rw [hx',sub_neg_eq_add]⟩)

theorem exists_scalar_skew [Module.Finite ℚ B] [Nontrivial B] (h : IsEvenFrameLattice τ W)
    (hΓ : τ.IsStableOrder h.order) {x : B} (hx : x ∈ h.order) (hl : x ∈ τ.lieAlgebra) :
    ∃ (n : ℤ) (z : B), z ∈ W ∧ τ z = -z ∧ (n : B) + z = x := by
  obtain ⟨q,hq⟩ := hl
  obtain ⟨z,hz,he⟩ := h.skew_part_mem hx
  have ht : τ z = -z := by
    apply cancel_double
    rw [← τ.apply_add,he,map_sub,τ.apply_apply,← neg_add,he,neg_sub]
  have hs : algebraMap ℚ B (q / 2) = x - z := by
    apply cancel_double
    rw [← map_add,show q/2 + q/2 = q by ring,← hq,sub_add_sub_comm,he]
    abel
  obtain ⟨n,hn⟩ := exists_int_of_scalar_mem_frameOrder hΓ
    (hs.symm ▸ h.order.sub_mem hx (h.skew_mem_order hz ht) : algebraMap ℚ B (q/2) ∈ h.order)
  rw [← hn,map_intCast] at hs
  exact ⟨n,z,hz,ht,by rw [hs,sub_add_cancel]⟩

end IsEvenFrameLattice

variable {a : Bˣ}

private theorem weighted_skew_iff (ht : IsFrameAdjoint σ a.val τ) (hs : σ a.val = a.val)
    (hm : M ≠ 0) {x y : B} (he : a.val * x = M • y) : τ x = -x ↔ σ y = -y := by
  have hf : a.val * τ x = M • σ y := by
    rw [← ht.adjoint,← map_nsmul σ.linear,← he,σ.apply_mul,hs]
  constructor
  · intro hx
    apply cancel_frame_nsmul hm
    rw [← hf,hx,mul_neg,he,smul_neg]
  · intro hy
    apply a.isUnit.mul_left_cancel
    rw [hf,hy,smul_neg,mul_neg,he]

local notation "L" => frameSkewLattice σ Λ

/-- Skew coordinate in the weighted lattice. -/
def weightedFrameSkew (a : Bˣ) (M : ℕ) (y : frameSkewLattice σ Λ) : B :=
  (↑a⁻¹ : B) * (M • (y.val : B))

theorem mul_weightedFrameSkew (a : Bˣ) (M : ℕ) (y : L) :
    a.val * weightedFrameSkew a M y = M • (y.val : B) := by
  rw [weightedFrameSkew,← mul_assoc,a.mul_inv,one_mul]

theorem weightedFrameSkew_mem (a : Bˣ) (M : ℕ) (y : L) :
    weightedFrameSkew a M y ∈ weightedFrameLattice a.val Λ M :=
  mem_weightedFrameLattice.mpr ⟨_,y.property,(mul_weightedFrameSkew a M y).symm⟩

theorem adjoint_weightedFrameSkew (ht : IsFrameAdjoint σ a.val τ) (hs : σ a.val = a.val)
    (hm : M ≠ 0) (y : L) : τ (weightedFrameSkew a M y) = -weightedFrameSkew a M y :=
  (weighted_skew_iff ht hs hm (mul_weightedFrameSkew a M y)).mpr
    ((σ.mem_rationalSkew_iff _).mp y.val.property)

namespace IsEvenFrameLattice
variable (h : IsEvenFrameLattice τ (weightedFrameLattice a.val Λ M))
  (ht : IsFrameAdjoint σ a.val τ) (hs : σ a.val = a.val) (hm : 0 < M)

include ht hs hm in
private theorem scalar_add_skew_mem (N : ℕ) (n : ℤ) (y : L) :
    N • ((n : B) + weightedFrameSkew a M y) ∈ τ.congruenceLieLattice h.order N := by
  have hy := adjoint_weightedFrameSkew ht hs hm.ne' y
  refine ⟨⟨_,h.order.add_mem (intCast_mem _ n) (h.skew_mem_order
    (weightedFrameSkew_mem a M y) hy),?_⟩,τ.lieAlgebra.nsmul_mem ?_ N⟩
  · exact Nat.cast_smul_eq_nsmul ℤ N _
  · refine ⟨(n:ℚ)+n,?_⟩
    rw [τ.apply_add,skew_int_cast,hy,map_add,map_intCast]
    abel

/-- Send integral scalar and skew coordinates to the congruence Lie lattice. -/
def lieMap (h : IsEvenFrameLattice τ (weightedFrameLattice a.val Λ M))
    (ht : IsFrameAdjoint σ a.val τ) (hs : σ a.val = a.val) (hm : 0 < M) (N : ℕ) :
    (ℤ × frameSkewLattice σ Λ) →ₗ[ℤ] τ.congruenceLieLattice h.order N :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun p => ⟨_,h.scalar_add_skew_mem ht hs hm N p.1 p.2⟩
    map_zero' := by
      apply Subtype.ext
      change N • (((0:ℤ) : B) + (↑a⁻¹ : B) * (M • (0:B))) = 0
      simp
    map_add' := by
      rintro ⟨n,x⟩ ⟨m,y⟩
      apply Subtype.ext
      change N • (((n + m : ℤ) : B) + (↑a⁻¹ : B) * (M • ((x.val : B) + y.val))) =
        N • ((n : B) + weightedFrameSkew a M x) + N • ((m : B) + weightedFrameSkew a M y)
      simp only [weightedFrameSkew,Int.cast_add,smul_add,mul_add]
      abel }

variable [Nontrivial B]

theorem lieMap_injective (hn : N ≠ 0) : Function.Injective (h.lieMap ht hs hm N) := by
  rintro ⟨n,x⟩ ⟨m,y⟩ he
  have he' : (n : B) + weightedFrameSkew a M x = (m : B) + weightedFrameSkew a M y :=
    cancel_frame_nsmul hn (congrArg Subtype.val he)
  have he'' := congrArg τ he'
  rw [τ.apply_add,τ.apply_add,skew_int_cast,skew_int_cast,
    adjoint_weightedFrameSkew ht hs hm.ne',adjoint_weightedFrameSkew ht hs hm.ne'] at he''
  have heq : (n : B) = (m : B) := by
    apply cancel_double
    calc
      _ = ((n:B) + weightedFrameSkew a M x) + ((n:B) + -weightedFrameSkew a M x) := by abel
      _ = _ := by rw [he',he'']; abel
  let : CharZero B := charZero_of_injective_ringHom (algebraMap ℚ B).injective
  refine Prod.ext (Int.cast_injective (α := B) heq) (Subtype.ext (Subtype.ext ?_))
  rw [heq] at he'
  apply cancel_frame_nsmul hm.ne'
  rw [← mul_weightedFrameSkew,← mul_weightedFrameSkew,add_left_cancel he']

variable [Module.Finite ℚ B]

theorem lieMap_surjective (hΓ : τ.IsStableOrder h.order) (hn : N ≠ 0) :
    Function.Surjective (h.lieMap ht hs hm N) := by
  rintro ⟨x,hx,hx'⟩
  change ∃ z ∈ h.order, (N:ℤ) • z = x at hx
  obtain ⟨z,hz,rfl⟩ := hx
  have hz' : z ∈ τ.lieAlgebra := by
    change (N : ℤ) • z ∈ τ.lieAlgebra at hx'
    rw [Nat.cast_smul_eq_nsmul ℤ,← Nat.cast_smul_eq_nsmul ℚ] at hx'
    simpa only [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn : (N : ℚ) ≠ 0)] using
      τ.lieAlgebra.smul_mem (N : ℚ)⁻¹ hx'
  obtain ⟨n,w,hw,hw',he⟩ := h.exists_scalar_skew hΓ hz hz'
  obtain ⟨y,hy,he'⟩ := mem_weightedFrameLattice.mp hw
  let t : L := ⟨⟨y,(σ.mem_rationalSkew_iff _).mpr
    ((weighted_skew_iff ht hs hm.ne' he'.symm).mp hw')⟩,hy⟩
  have hw'' : weightedFrameSkew a M t = w :=
    a.isUnit.mul_left_cancel ((mul_weightedFrameSkew a M t).trans he')
  refine ⟨(n,t),Subtype.ext ?_⟩
  change N • ((n:B) + weightedFrameSkew a M t) = (N : ℤ) • z
  rw [hw'',he,Nat.cast_smul_eq_nsmul ℤ]

/-- Integral coordinates for the split order at a nonzero level. -/
def lieEquiv (h : IsEvenFrameLattice τ (weightedFrameLattice a.val Λ M))
    (ht : IsFrameAdjoint σ a.val τ) (hs : σ a.val = a.val) (hm : 0 < M)
    (hΓ : τ.IsStableOrder h.order) (hn : N ≠ 0) :
    (ℤ × frameSkewLattice σ Λ) ≃ₗ[ℤ] τ.congruenceLieLattice h.order N :=
  LinearEquiv.ofBijective (h.lieMap ht hs hm N)
    ⟨h.lieMap_injective ht hs hm hn,h.lieMap_surjective ht hs hm hΓ hn⟩

theorem lieEquiv_apply (hΓ : τ.IsStableOrder h.order) (hn : N ≠ 0) (n : ℤ) (y : L) :
    (h.lieEquiv ht hs hm hΓ hn (n,y) : B) = N • ((n:B) + weightedFrameSkew a M y) := rfl

end IsEvenFrameLattice
end Langlands.Global.WeilSiegel
