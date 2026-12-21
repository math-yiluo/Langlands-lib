import Langlands.Global.HermitianOrthogonalDiagonal
import Langlands.Global.HermitianExtendedLevi

/-! # Splitting a hyperbolic plane off an isotropic diagonal form -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Langlands.Shimura Module
namespace Langlands.Global.WeilSiegel

variable {ι κ D : Type} [Fintype ι]
section
variable [Ring D] [Algebra ℚ D]

private theorem trace_half_exists (θ : AlgebraInvolution ℚ D) (x : D) (hx : θ x = x) :
    ∃ t, t + θ t = x := by
  refine ⟨(2:ℚ)⁻¹ • x,?_⟩
  rw [θ.apply_smul,hx,← add_smul,show (2:ℚ)⁻¹ + (2:ℚ)⁻¹ = 1 by norm_num,one_smul]

/-- Extend a rational linear map by two right columns. -/
def adjoinHyperbolicColumns (f : (κ → D) →ₗ[ℚ] (ι → D)) (u v : ι → D) :
    ((κ → D) × D × D) →ₗ[ℚ] (ι → D) where
  toFun x := f x.1 + (fun i => u i * x.2.1) + fun i => v i * x.2.2
  map_add' x y := by ext i; simp [mul_add]; abel
  map_smul' r x := by ext i; simp [smul_add]
end

variable [DivisionRing D] [Algebra ℚ D] (θ : AlgebraInvolution ℚ D) (c : ι → D)
    (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
local notation "V" => (ι → D)
local notation "P" => diagonalPair θ c
include hc hu

theorem diagonalPair_dual (x : V) (hx : x ≠ 0) : ∃ y, P x y = 1 := by
  have hex : ∃ y, P x y ≠ 0 := by
    by_contra! h
    apply hx
    apply diagonalPair_separates θ c hu
    intro z
    rw [diagonalPair_zero_swap θ c hc (h z)]
    simp [diagonalPair]
  obtain ⟨y,hy⟩ := hex
  refine ⟨fun i => y i * (P x y)⁻¹,?_⟩
  rw [diagonalPair_right,mul_inv_cancel₀ hy]

theorem exists_hyperbolic_partner (u : V) (hne : u ≠ 0) (h₁ : P u u = 0) :
    ∃ v, P u v = 1 ∧ P v v = 0 := by
  obtain ⟨y,hy⟩ := diagonalPair_dual θ c hc hu u hne
  have hy' : P y u = 1 := by rw [← diagonalPair_swap θ c hc,hy,θ.apply_one]
  obtain ⟨t,ht⟩ := trace_half_exists θ (P y y) (diagonalPair_swap θ c hc y y)
  refine ⟨y - (fun i => u i * t),?_,?_⟩
  · rw [diagonalPair_sub_right,diagonalPair_right,h₁,hy,zero_mul,sub_zero]
  · rw [diagonalPair_sub_left,diagonalPair_left,diagonalPair_sub_right,
      diagonalPair_sub_right,diagonalPair_right,diagonalPair_right,hy,hy',h₁,
      one_mul,zero_mul,sub_zero,mul_one,← ht,add_sub_cancel_left,sub_self]

private theorem regular_plane_complement (u v : V) (h₁ : P u u = 0) (h₂ : P u v = 1)
    (h₃ : P v v = 0) :
    let W := LinearMap.ker (diagonalBilinear θ c u) ⊓ LinearMap.ker (diagonalBilinear θ c v)
    IsRegularDiagonalSubspace θ c W ∧
      ∀ y : V, y - (fun i => v i * P u y) - (fun i => u i * P v y) ∈ W := by
  have hvu : P v u = 1 := by rw [← diagonalPair_swap θ c hc,h₂,θ.apply_one]
  let W := LinearMap.ker (diagonalBilinear θ c u) ⊓ LinearMap.ker (diagonalBilinear θ c v)
  have proj (y : V) : y - (fun i => v i * P u y) - (fun i => u i * P v y) ∈ W := by
    refine ⟨LinearMap.mem_ker.mpr ?_,LinearMap.mem_ker.mpr ?_⟩
    · change P u (y - _ - _) = 0
      simp only [diagonalPair_sub_right,diagonalPair_right,h₁,h₂,zero_mul,one_mul,sub_self]
    · change P v (y - _ - _) = 0
      simp only [diagonalPair_sub_right,diagonalPair_right,h₃,hvu,zero_mul,one_mul,sub_zero,
        sub_self]
  refine ⟨⟨?_,?_⟩,proj⟩
  · intro x hx t
    have hux : P u x = 0 := LinearMap.mem_ker.mp hx.1
    have hvx : P v x = 0 := LinearMap.mem_ker.mp hx.2
    refine ⟨LinearMap.mem_ker.mpr ?_,LinearMap.mem_ker.mpr ?_⟩
    · change P u (fun i => x i * t) = 0
      rw [diagonalPair_right,hux,zero_mul]
    · change P v (fun i => x i * t) = 0
      rw [diagonalPair_right,hvx,zero_mul]
  · intro x hx hx0
    have hux : P u x = 0 := LinearMap.mem_ker.mp hx.1
    have hvx : P v x = 0 := LinearMap.mem_ker.mp hx.2
    obtain ⟨y,hy⟩ := diagonalPair_dual θ c hc hu x hx0
    refine ⟨_,proj y,?_⟩
    simp only [diagonalPair_sub_right,diagonalPair_right,hy,diagonalPair_zero_swap θ c hc hux,
      diagonalPair_zero_swap θ c hc hvx,zero_mul,sub_zero]

/-- An isotropic diagonal form with symmetric unit coefficients is an orthogonal sum
of a diagonal form of rank two less and a hyperbolic plane. -/
theorem exists_hyperbolic_splitting [Module.Finite ℚ D]
    (hiso : ∃ u : V, u ≠ 0 ∧ P u u = 0) :
    ∃ (κ : Type) (_ : Fintype κ) (d : κ → D) (e : ((κ → D) × D × D) ≃ₗ[ℚ] V),
      (∀ i, θ (d i) = d i) ∧ (∀ i, IsUnit (d i)) ∧ Fintype.card ι = Fintype.card κ + 2 ∧
      ∀ x y, P (e x) (e y) = extendedFramePair θ d x y := by
  obtain ⟨u,hne,h₁⟩ := hiso
  obtain ⟨v,h₂,h₃⟩ := exists_hyperbolic_partner θ c hc hu u hne h₁
  have hvu : P v u = 1 := by rw [← diagonalPair_swap θ c hc,h₂,θ.apply_one]
  obtain ⟨hW,hproj⟩ := regular_plane_complement θ c hc hu u v h₁ h₂ h₃
  obtain ⟨κ,hκ,d,f,hd,hd',hf,hform⟩ := hW.exists_diagonal θ c hc
  have horth (x : κ → D) : P u (f x) = 0 ∧ P v (f x) = 0 := by
    have h := LinearMap.mem_range_self f x
    rw [hf] at h
    exact ⟨LinearMap.mem_ker.mp h.1,LinearMap.mem_ker.mp h.2⟩
  let F := adjoinHyperbolicColumns f u v
  have hpair (x y : (κ → D) × D × D) : P (F x) (F y) = extendedFramePair θ d x y := by
    change P (f x.1 + (fun i => u i * x.2.1) + fun i => v i * x.2.2)
      (f y.1 + (fun i => u i * y.2.1) + fun i => v i * y.2.2) = _
    simp only [extendedFramePair,diagonalPair_add_left,diagonalPair_add_right,
      diagonalPair_left,diagonalPair_right,hform,h₁,h₂,h₃,hvu,(horth y.1).1,(horth y.1).2,
      diagonalPair_zero_swap θ c hc (horth x.1).1,diagonalPair_zero_swap θ c hc (horth x.1).2,
      mul_zero,mul_one,add_zero,zero_add,add_assoc]
    abel
  have hinj : Function.Injective F := by
    intro x y hxy
    apply extendedFramePair_separates θ d hd'
    intro z
    rw [← hpair,← hpair,hxy]
  have hsurj : Function.Surjective F := by
    intro y
    have h := hproj y
    rw [← hf] at h
    obtain ⟨x,hx⟩ := h
    refine ⟨(x,P v y,P u y),?_⟩
    change f x + (fun i => u i * P v y) + (fun i => v i * P u y) = y
    rw [hx,sub_add_cancel,sub_add_cancel]
  let e := LinearEquiv.ofBijective F ⟨hinj,hsurj⟩
  refine ⟨κ,hκ,d,e,hd,hd',?_,hpair⟩
  have h := e.finrank_eq.symm
  simp only [finrank_prod,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  apply mul_right_cancel₀ (finrank_pos (R := ℚ) (M := D)).ne'
  rw [h,add_mul,two_mul]

end Langlands.Global.WeilSiegel
