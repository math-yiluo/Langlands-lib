import Langlands.Global.HermitianDiagonalIsometries

/-! # Orthogonal coordinates on regular subspaces of diagonal hermitian spaces -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Langlands.Shimura Module
namespace Langlands.Global.WeilSiegel

variable {ι D : Type} [Fintype ι] [DivisionRing D] [Algebra ℚ D]
  (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "V" => (ι → D)
local notation "P" => diagonalPair θ c

/-- A right subspace in which every nonzero vector pairs to one with some vector. -/
structure IsRegularDiagonalSubspace (W : Submodule ℚ (ι → D)) : Prop where
  closed : ∀ x ∈ W, ∀ t : D, (fun i => x i * t) ∈ W
  dual : ∀ x ∈ W, x ≠ 0 → ∃ y ∈ W, diagonalPair θ c x y = 1

theorem diagonalPair_sub_right (x y z : V) : P x (y - z) = P x y - P x z :=
  map_sub (diagonalBilinear θ c x) y z

theorem diagonalPair_sub_left (x y z : V) : P (x - y) z = P x z - P y z :=
  congrArg (fun f : V →ₗ[ℚ] D => f z) (map_sub (diagonalBilinear θ c) x y)

variable (hc : ∀ i, θ (c i) = c i) {W : Submodule ℚ (ι → D)}
include hc

theorem diagonalPair_zero_swap {x y : V} (h : P x y = 0) : P y x = 0 := by
  rw [← diagonalPair_swap θ c hc,h,θ.apply_zero]

theorem IsRegularDiagonalSubspace.exists_nonisotropic
    (hW : IsRegularDiagonalSubspace θ c W) (h : W ≠ ⊥) : ∃ u ∈ W, P u u ≠ 0 := by
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨y,hy,hxy⟩ := hW.dual x hx hx0
  have hyx : P y x = 1 := by rw [← diagonalPair_swap θ c hc,hxy,θ.apply_one]
  by_contra! h0
  have hsum := h0 (x+y) (W.add_mem hx hy)
  rw [diagonalPair_add_left,diagonalPair_add_right,diagonalPair_add_right,
    h0 x hx,h0 y hy,hxy,hyx,zero_add,add_zero] at hsum
  have : (1:ℚ) + 1 = 0 := (algebraMap ℚ D).injective (by rw [map_add,map_one,map_zero,hsum])
  norm_num at this

private theorem split_regular_line (hW : IsRegularDiagonalSubspace θ c W)
    {u : V} (hu : u ∈ W) (ha : P u u ≠ 0) :
    let T := W ⊓ LinearMap.ker (diagonalBilinear θ c u)
    IsRegularDiagonalSubspace θ c T ∧ (∀ y ∈ W, ∃ t : D, y - (fun i => u i * t) ∈ T) := by
  let T := W ⊓ LinearMap.ker (diagonalBilinear θ c u)
  have proj : ∀ y ∈ W, ∃ t : D, y - (fun i => u i * t) ∈ T := by
    intro y hy
    refine ⟨(P u u)⁻¹ * P u y, W.sub_mem hy (hW.closed u hu _), LinearMap.mem_ker.mpr ?_⟩
    change P u (y - _) = 0
    rw [diagonalPair_sub_right,diagonalPair_right,mul_inv_cancel_left₀ ha,sub_self]
  refine ⟨⟨?_,?_⟩,proj⟩
  · intro x hx t
    have hx' : P u x = 0 := LinearMap.mem_ker.mp hx.2
    refine ⟨hW.closed x hx.1 t,LinearMap.mem_ker.mpr ?_⟩
    change P u (fun i => x i * t) = 0
    rw [diagonalPair_right,hx',zero_mul]
  · intro x hx hx0
    have hx' : P u x = 0 := LinearMap.mem_ker.mp hx.2
    obtain ⟨y,hy,hxy⟩ := hW.dual x hx.1 hx0
    obtain ⟨t,ht⟩ := proj y hy
    refine ⟨_,ht,?_⟩
    rw [diagonalPair_sub_right,diagonalPair_right,diagonalPair_zero_swap θ c hc hx',
      zero_mul,sub_zero,hxy]

/-- Diagonalization by successively splitting off nonisotropic right lines. -/
theorem IsRegularDiagonalSubspace.exists_diagonal [Module.Finite ℚ D]
    (hW : IsRegularDiagonalSubspace θ c W) :
    ∃ (κ : Type) (_ : Fintype κ) (d : κ → D) (f : (κ → D) →ₗ[ℚ] V),
      (∀ i, θ (d i) = d i) ∧ (∀ i, IsUnit (d i)) ∧ LinearMap.range f = W ∧
      ∀ x y, P (f x) (f y) = diagonalPair θ d x y := by
  classical
  induction n : finrank ℚ W using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases h : W = ⊥
    · refine ⟨Empty,inferInstance,0,0,isEmptyElim,isEmptyElim,by simp [h],?_⟩
      intro x y
      simp [diagonalPair]
    obtain ⟨u,hu,ha⟩ := hW.exists_nonisotropic θ c hc h
    let T := W ⊓ LinearMap.ker (diagonalBilinear θ c u)
    have hlt : T < W := by
      refine lt_of_le_not_ge inf_le_left fun hle => ha ?_
      exact LinearMap.mem_ker.mp (hle hu).2
    obtain ⟨hT,hproj⟩ := split_regular_line θ c hc hW hu ha
    obtain ⟨κ,hκ,d,f,hd,hd',hf,hform⟩ := ih (finrank ℚ T)
      (n ▸ Submodule.finrank_lt_finrank_of_lt hlt) hT rfl
    have hfT (x : κ → D) : f x ∈ T := by
      change LinearMap.range f = T at hf
      rw [← hf]
      exact LinearMap.mem_range_self f x
    have hperp (x : κ → D) : P u (f x) = 0 := LinearMap.mem_ker.mp (hfT x).2
    let F : (Option κ → D) →ₗ[ℚ] V := {
      toFun x := f (x ∘ some) + fun i => u i * x none
      map_add' x y := by
        rw [show (x+y) ∘ some = x ∘ some + y ∘ some from rfl,map_add]
        ext i
        simp only [Pi.add_apply,mul_add]
        abel
      map_smul' r x := by
        rw [show (r • x) ∘ some = r • (x ∘ some) from rfl,map_smul]
        ext i
        simp
        exact ((inferInstance : Module ℚ D).smul_add r (f (x ∘ some) i) (u i * x none)).symm }
    refine ⟨Option κ,inferInstance,fun k => k.elim (P u u) d,F,?_,?_,?_,?_⟩
    · rintro (_|k)
      · exact diagonalPair_swap θ c hc u u
      · exact hd k
    · rintro (_|k)
      · exact isUnit_iff_ne_zero.mpr ha
      · exact hd' k
    · apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        exact W.add_mem (hfT _).1 (hW.closed u hu _)
      · intro y hy
        obtain ⟨t,ht⟩ := hproj y hy
        rw [← hf] at ht
        obtain ⟨x,hx⟩ := ht
        refine ⟨fun k => k.elim t x,?_⟩
        change f x + (fun i => u i * t) = y
        rw [hx,sub_add_cancel]
    · intro x y
      change P (f (x ∘ some) + fun i => u i * x none)
        (f (y ∘ some) + fun i => u i * y none) = _
      rw [diagonalPair_add_left,diagonalPair_add_right,diagonalPair_add_right,
        hform,diagonalPair_left,diagonalPair_left,diagonalPair_right,diagonalPair_right,
        hperp,diagonalPair_zero_swap θ c hc (hperp _),zero_mul,mul_zero,add_zero,zero_add]
      unfold diagonalPair
      rw [Fintype.sum_option]
      simp only [Option.elim_none,Option.elim_some,Function.comp_apply,mul_assoc,add_comm]

end Langlands.Global.WeilSiegel
