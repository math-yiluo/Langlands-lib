import Langlands.Global.HermitianSplitLie

/-! # Scalar square roots on the exceptional finite places -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Langlands.Shimura Set Filter Topology

namespace Langlands.Global.WeilSiegel

local notation "Af" => FiniteAdeles ℚ
local notation "Zf" => integralFiniteAdeles ℚ
local notation "V" => FinitePlace ℚ
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ

/-- Powers of the half level in the integral adeles on a finite set of places. -/
def frameScalarFiltration (S : Finset V) (K : ℕ) : ℕ → AddSubgroup Af :=
  framePowerFiltration (K:Af) (framePlaceProjector S) (integralFiniteAdeles ℚ).toAddSubgroup

variable {S : Finset V} {K : ℕ}
local notation "e" => framePlaceProjector S
local notation "J" => frameScalarFiltration S K

private theorem mem_scalar_filtration {x : Af} {n : ℕ} :
    x ∈ J n ↔ ∃ y ∈ Zf, (e * (K:Af)^n) * y = x := Iff.rfl

private theorem mem_scalar_zero {x : Af} :
    x ∈ J 0 ↔ ∃ y ∈ Zf, e * y = x := by rw [mem_scalar_filtration,pow_zero,mul_one]

private theorem integral_of_mem_zero {x : Af} (hx : x ∈ J 0) : x ∈ Zf := by
  obtain ⟨y,hy,rfl⟩ := mem_scalar_zero.mp hx
  exact (Zf).mul_mem (framePlaceProjector_integral S) hy

private theorem scalar_gain {n : ℕ} {x y : Af} (hx : x ∈ J n) (hy : y ∈ Zf) :
    (K:Af)*y*x ∈ J (n+1) := by
  obtain ⟨z,hz,rfl⟩ := mem_scalar_filtration.mp hx
  exact mem_scalar_filtration.mpr ⟨y*z,(Zf).mul_mem hy hz,by rw [pow_succ]; ac_rfl⟩

theorem separated_frameScalarFiltration (hd : framePlaceModulus S ∣ K) :
    IsSeparatedCompactFiltration J where
  compact n := (isCompact_integralFiniteAdeles ℚ).image (continuous_const_smul (e * (K:Af)^n))
  step n x hx := by
    obtain ⟨y,hy,rfl⟩ := mem_scalar_filtration.mp hx
    exact mem_scalar_filtration.mpr ⟨(K:Af)*y,(Zf).mul_mem (natCast_mem _ K) hy,
      by rw [pow_succ]; ac_rfl⟩
  separated x hx := by
    by_contra hne
    have ho : IsOpen {p : Af × Af | p.1 * p.2 ≠ x} :=
      isClosed_singleton.isOpen_compl.preimage (continuous_fst.mul continuous_snd)
    have hsub : ({0} : Set Af) ×ˢ (Zf : Set Af) ⊆ {p : Af × Af | p.1 * p.2 ≠ x} := by
      rintro ⟨r,y⟩ ⟨hr,_⟩
      change r = 0 at hr
      exact show r * y ≠ x by rw [hr,zero_mul]; exact Ne.symm hne
    obtain ⟨U,W,hU,_,hu,hw,hUW⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_integralFiniteAdeles ℚ) ho hsub
    obtain ⟨n,hn⟩ := ((tendsto_framePlaceProjector_pow S hd).eventually
      (hU.mem_nhds (hu (mem_singleton 0)))).exists
    obtain ⟨y,hy,hyx⟩ := mem_scalar_filtration.mp (hx n)
    exact hUW (show (e * (K:Af)^n,y) ∈ U ×ˢ W from ⟨hn,hw hy⟩) hyx

private theorem solve_scalar_quadratic (hd : framePlaceModulus S ∣ K) {q : Af} (hq : q ∈ Zf) :
    ∃ x ∈ J 0, x + (K:Af)*x*x = e*q := by
  let f : Af → Af := fun x => e*q - (K:Af)*x*x
  have h := separated_frameScalarFiltration hd
  have h0 : MapsTo f (J 0) (J 0) := by
    intro x hx
    exact (J 0).sub_mem (mem_scalar_zero.mpr ⟨q,hq,rfl⟩)
      (h.step 0 (scalar_gain hx (integral_of_mem_zero hx)))
  obtain ⟨x,⟨hx,hf⟩,_⟩ := h.fixedPoint f (by unfold f; fun_prop) h0 (by
    intro n x hx y hy hxy
    have hsum : x + y ∈ Zf := (Zf).add_mem (integral_of_mem_zero hx) (integral_of_mem_zero hy)
    rw [show f x - f y = -((K:Af)*(x+y)*(x-y)) by unfold f; ring]
    exact (J _).neg_mem (scalar_gain hxy hsum))
  exact ⟨x,hx,(eq_sub_iff_add_eq.mp hf.symm)⟩

private theorem unit_of_mem_scalar_zero (hd : framePlaceModulus S ∣ K) {x : Af} (hx : x ∈ J 0) :
    ∃ u : Afˣ, u.val = 1 + ((2*K:ℕ):Af)*x ∧ (↑u⁻¹ : Af) ∈ Zf := by
  let w := ((2*K:ℕ):Af)*x
  have h := separated_frameScalarFiltration hd
  have hg (n : ℕ) (z : Af) (hz : z ∈ J n) : w*z ∈ J (n+1) := by
    have hi : 2*x ∈ Zf := (Zf).mul_mem (by norm_num) (integral_of_mem_zero hx)
    rw [show w = (K:Af)*(2*x) by unfold w; push_cast; ring]
    exact scalar_gain hz hi
  have hw : w ∈ J 0 := by
    obtain ⟨y,hy,he⟩ := mem_scalar_zero.mp hx
    refine mem_scalar_zero.mpr ⟨((2*K:ℕ):Af)*y,(Zf).mul_mem (natCast_mem _ _) hy,?_⟩
    unfold w
    rw [← he,mul_left_comm]
  obtain ⟨u,z,hu,hz,he⟩ := h.exists_inv_correction 1 w hw
    (by simpa only [inv_one,Units.val_one,mul_one] using hg)
    (by simpa only [inv_one,Units.val_one,mul_one,mul_comm w] using hg)
  refine ⟨u,hu,?_⟩
  rw [he,inv_one,Units.val_one,one_mul,mul_one]
  exact (Zf).add_mem (Zf).one_mem (integral_of_mem_zero hz)

/-- The projected multiplier has a square root congruent to one, with its
inverse also congruent to one. This includes places above two. -/
theorem exists_frameScalarRoot {N : ℕ} (hd : 2 * framePlaceModulus S ∣ N)
    {r : Af} (hr : r - 1 ∈ frameScalarLevel (2*N)) :
    ∃ u : Afˣ, u.val - 1 ∈ frameScalarLevel N ∧ (↑u⁻¹ : Af) - 1 ∈ frameScalarLevel N ∧
      u.val * u.val = 1 + e*(r - 1) := by
  obtain ⟨k,hk⟩ := hd
  rw [mul_assoc] at hk
  let K := framePlaceModulus S * k
  have hK : framePlaceModulus S ∣ K := dvd_mul_right _ _
  obtain ⟨q,hq,he⟩ := mem_frameScaledOrder.mp hr
  obtain ⟨x,hx,hsol⟩ := solve_scalar_quadratic hK hq
  obtain ⟨u,hu,hi⟩ := unit_of_mem_scalar_zero hK hx
  have hv : u.val - 1 ∈ frameScalarLevel N := mem_frameScaledOrder.mpr
    ⟨x,integral_of_mem_zero hx,by rw [nsmul_eq_mul,hu,add_sub_cancel_left,hk]⟩
  refine ⟨u,hv,?_,?_⟩
  · have he' : (↑u⁻¹ : Af) - 1 = -((u.val - 1)*(↑u⁻¹ : Af)) := by
      rw [sub_mul,u.mul_inv,one_mul,neg_sub]
    rw [he']
    exact (frameScalarLevel N).neg_mem (mul_mem_frameScaledOrder hv hi)
  · rw [hu,← he,nsmul_eq_mul,show N = 2*K from hk]
    push_cast
    linear_combination 4 * (K : Af) * hsol

end Langlands.Global.WeilSiegel
