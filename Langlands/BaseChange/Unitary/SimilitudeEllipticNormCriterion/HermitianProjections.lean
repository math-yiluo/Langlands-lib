import Langlands.LinearAlgebra.EpsilonHermitian.Witt
import Mathlib.LinearAlgebra.Projection

/-! # Conjugacy of orthogonal adjoint projections -/

noncomputable section

set_option autoImplicit false

namespace Langlands.EpsilonHermitianForm

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {τ : _root_.RingInvo K} {h : EpsilonHermitianForm τ 1 V}

/-- Two complementary isotropic projections on a hyperbolic summand. -/
structure AdjointProjections (h : EpsilonHermitianForm τ 1 V) where
  left : Module.End K V
  right : Module.End K V
  left_idempotent : IsIdempotentElem left
  right_idempotent : IsIdempotentElem right
  left_mul_right : left * right = 0
  right_mul_left : right * left = 0
  adjoint : ∀ x y, h (left x) y = h x (right y)

namespace AdjointProjections

variable (P : AdjointProjections h) (hh : h.Nondegenerate)

private theorem adjoint_right (x y : V) : h (P.right x) y = h x (P.left y) := by
  rw [h.conj_swap y (P.right x), ← P.adjoint, ← h.conj_swap]

include hh in
private theorem orthogonal_left : h.orthogonal P.left.range = P.right.ker := by
  ext v
  rw [h.mem_orthogonal', LinearMap.mem_ker]
  constructor
  · intro hv
    apply hh.eq_zero_of_right
    intro x
    rw [← P.adjoint]
    exact hv (P.left x) ⟨x, rfl⟩
  · rintro hv _ ⟨x, rfl⟩
    rw [P.adjoint, hv, h.map_zero_right]

include hh in
private theorem orthogonal_right : h.orthogonal P.right.range = P.left.ker := by
  ext v
  rw [h.mem_orthogonal', LinearMap.mem_ker]
  constructor
  · intro hv
    apply hh.eq_zero_of_right
    intro x
    rw [← P.adjoint_right]
    exact hv (P.right x) ⟨x, rfl⟩
  · rintro hv _ ⟨x, rfl⟩
    rw [P.adjoint_right, hv, h.map_zero_right]

private theorem left_isotropic : h.IsTotallyIsotropic P.left.range := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [P.adjoint, show P.right (P.left y) = 0 from LinearMap.congr_fun P.right_mul_left y,
    h.map_zero_right]

private theorem right_isotropic : h.IsTotallyIsotropic P.right.range := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [P.adjoint_right, show P.left (P.right y) = 0 from LinearMap.congr_fun P.left_mul_right y,
    h.map_zero_right]

abbrev hyperbolic : Submodule K V := P.left.range ⊔ P.right.range

include hh

private theorem isCompl_orthogonal_left :
    IsCompl (h.orthogonal P.left.range) P.right.range := by
  rw [P.orthogonal_left hh]
  exact (LinearMap.IsIdempotentElem.isCompl P.right_idempotent).symm

variable [FiniteDimensional K V]

private theorem finrank_right :
    Module.finrank K P.right.range = Module.finrank K P.left.range := by
  have hr := P.right.finrank_range_add_finrank_ker
  have ho := h.finrank_add_finrank_orthogonal hh P.left.range
  rw [P.orthogonal_left hh] at ho
  omega

private theorem finrank_hyperbolic :
    Module.finrank K P.hyperbolic = 2 * Module.finrank K P.left.range := by
  have hd := h.disjoint_of_isCompl_orthogonal P.left_isotropic (P.isCompl_orthogonal_left hh)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq P.left.range P.right.range
  rw [disjoint_iff.mp hd, finrank_bot, add_zero, P.finrank_right hh] at hdim
  change Module.finrank K P.hyperbolic = _ at hdim
  omega

/-- Each image has dimension at most half the ambient dimension. -/
theorem two_mul_finrank_left_le :
    2 * Module.finrank K P.left.range ≤ Module.finrank K V := by
  rw [← P.finrank_hyperbolic hh]
  exact Submodule.finrank_le P.hyperbolic

private theorem exists_standardBasis {k : ℕ} (hk : Module.finrank K P.left.range = k) :
    ∃ B : (h.restrict P.hyperbolic).StandardBasis (Fin k),
      B.lagrangianFst.map P.hyperbolic.subtype = P.left.range ∧
      B.lagrangianSnd.map P.hyperbolic.subtype = P.right.range := by
  classical
  let W := P.hyperbolic
  let X := P.left.range.comap W.subtype
  let Y := P.right.range.comap W.subtype
  have hXW : P.left.range ≤ W := le_sup_left
  have hYW : P.right.range ≤ W := le_sup_right
  have hdX : Module.finrank K X = k :=
    (Submodule.comapSubtypeEquivOfLe hXW).finrank_eq.trans hk
  have hdY : Module.finrank K Y = k :=
    (Submodule.comapSubtypeEquivOfLe hYW).finrank_eq.trans ((P.finrank_right hh).trans hk)
  have hdW : Module.finrank K W = 2 * k := (P.finrank_hyperbolic hh).trans (congrArg (2 * ·) hk)
  have hnd := h.restrict_sup_nondegenerate hh P.left_isotropic (P.isCompl_orthogonal_left hh)
  have hiX : (h.restrict W).IsTotallyIsotropic X :=
    fun x hx y hy => P.left_isotropic x hx y hy
  have hiY : (h.restrict W).IsTotallyIsotropic Y :=
    fun x hx y hy => P.right_isotropic x hx y hy
  have hlagX := (h.restrict W).isLagrangian_of_two_mul_finrank hnd hiX (by rw [hdX, hdW])
  have hlagY := (h.restrict W).isLagrangian_of_two_mul_finrank hnd hiY (by rw [hdY, hdW])
  have hc : IsCompl X Y := by
    rw [hlagX.isCompl_iff_disjoint hnd hlagY, Submodule.disjoint_def]
    have hd := h.disjoint_of_isCompl_orthogonal P.left_isotropic (P.isCompl_orthogonal_left hh)
    exact fun x hx hy => Subtype.ext (Submodule.disjoint_def.mp hd (x : V) hx hy)
  obtain ⟨B, -, hBX, hBY⟩ := EpsilonHermitianForm.exists_standardBasis hnd hlagX hlagY hc
    (Module.finBasisOfFinrankEq K X hdX)
  refine ⟨B, ?_, ?_⟩
  · rw [hBX, Submodule.map_comap_eq_of_le]
    rwa [Submodule.range_subtype]
  · rw [hBY, Submodule.map_comap_eq_of_le]
    rwa [Submodule.range_subtype]

/-- Witt extension conjugates two pairs of orthogonal adjoint projections
whose left images have the same dimension. -/
theorem exists_isometry_intertwine [NeZero (2 : K)] (Q : AdjointProjections h)
    (hd : Module.finrank K P.left.range = Module.finrank K Q.left.range) :
    ∃ g : h.isometryGroup,
      (∀ x : V, (g : V ≃ₗ[K] V) (P.left x) = Q.left ((g : V ≃ₗ[K] V) x)) ∧
      (∀ x : V, (g : V ≃ₗ[K] V) (P.right x) = Q.right ((g : V ≃ₗ[K] V) x)) := by
  classical
  obtain ⟨B, hBL, hBR⟩ := P.exists_standardBasis hh hd
  obtain ⟨C, hCL, hCR⟩ := Q.exists_standardBasis hh rfl
  let φ := B.isometryEquiv C
  obtain ⟨g, hg, -, -⟩ := h.exists_isometry_of_isometryEquiv hh φ
  let g' := (g : V ≃ₗ[K] V).toLinearMap
  have hB (i : Fin (Module.finrank K Q.left.range) ⊕ Fin (Module.finrank K Q.left.range)) :
      g' (B.basis i : V) = (C.basis i : V) := by
    change (g : V ≃ₗ[K] V) (B.basis i) = _
    rw [hg, StandardBasis.isometryEquiv_apply_basis]
  have hl : P.left.range.map g' = Q.left.range := by
    calc
      _ = (B.lagrangianFst.map P.hyperbolic.subtype).map g' :=
        congrArg (Submodule.map g') hBL.symm
      _ = C.lagrangianFst.map Q.hyperbolic.subtype := by
        simp only [StandardBasis.lagrangianFst, Submodule.map_span, ← Set.range_comp]
        exact congrArg (Submodule.span K) (congrArg Set.range (funext fun i => hB (.inl i)))
      _ = _ := hCL
  have hr : P.right.range.map g' = Q.right.range := by
    calc
      _ = (B.lagrangianSnd.map P.hyperbolic.subtype).map g' :=
        congrArg (Submodule.map g') hBR.symm
      _ = C.lagrangianSnd.map Q.hyperbolic.subtype := by
        simp only [StandardBasis.lagrangianSnd, Submodule.map_span, ← Set.range_comp]
        exact congrArg (Submodule.span K) (congrArg Set.range (funext fun i => hB (.inr i)))
      _ = _ := hCR
  have hk : P.left.ker.map g' = Q.left.ker := by
    rw [← P.orthogonal_right hh, ← Q.orthogonal_right hh]
    exact (h.map_orthogonal g P.right.range).trans (congrArg h.orthogonal hr)
  have hgL (x : V) : g' (P.left x) = Q.left (g' x) := by
    have hmem : g' (P.left x) ∈ Q.left.range := hl ▸ ⟨P.left x, ⟨x, rfl⟩, rfl⟩
    have hker : x - P.left x ∈ P.left.ker := by
      rw [LinearMap.mem_ker, map_sub,
        ← show (P.left * P.left) x = P.left (P.left x) from rfl, P.left_idempotent.eq, sub_self]
    have hzero : Q.left (g' (x - P.left x)) = 0 :=
      LinearMap.mem_ker.mp (hk ▸ ⟨x - P.left x, hker, rfl⟩)
    rw [map_sub, map_sub, LinearMap.IsIdempotentElem.mem_range_iff Q.left_idempotent |>.mp hmem]
      at hzero
    exact (sub_eq_zero.mp hzero).symm
  refine ⟨g, hgL, fun x => ?_⟩
  apply hh.ext_right
  intro y
  obtain ⟨z, rfl⟩ := (g : V ≃ₗ[K] V).surjective y
  change h (g' z) (g' (P.right x)) = h (g' z) (Q.right (g' x))
  rw [← Q.adjoint, ← hgL]
  exact (h.isometryGroup_apply g z (P.right x)).trans
    ((P.adjoint z x).symm.trans (h.isometryGroup_apply g (P.left z) x).symm)

end AdjointProjections

end Langlands.EpsilonHermitianForm
