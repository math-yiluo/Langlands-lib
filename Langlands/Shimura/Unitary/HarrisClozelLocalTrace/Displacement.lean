import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.FiniteTrace
import Langlands.LocalField.RingEquivTransport
import Langlands.Shimura.Unitary.HarrisClozelLocalTraceStatement

/-!
# Displacement of a contributing vertex under the twist
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open Matrix GeneralLinear GeneralLinear.Iwasawa GeneralLinear.Cartan ValuativeRel Finset

variable {F : Type} [Field F] [ValuativeRel F] {π : Fˣ} (hp : IsUniformizingElement (valuation F) π)
  {n : ℕ}

include hp in
lemma level_torus_iff {a : Fin n → ℤ} {s : ℤ} :
    Level (valuation F) π s (torus π a).val ↔ ∀ i, s ≤ a i := by
  have he (i : Fin n) : valuation F ((torus π a) i i) ≤ valuation F (π : F)^s ↔ s ≤ a i := by
    rw [torus_val, diagonal_apply_eq, Units.val_zpow_eq_zpow_val, map_zpow₀,
      zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos _ π) hp.1]
  refine ⟨fun h i => (he i).mp (h i i),fun h i j => ?_⟩
  by_cases hij : i = j
  · subst j; exact (he i).mpr (h i)
  rw [torus_val,diagonal_apply_ne _ hij,map_zero]
  exact zero_le

lemma level_coord_iff {x : GeneralLinear n F} {s : ℤ} :
    Level (valuation F) π s x.val ↔ ∀ i, s ≤ coord hp x i := by
  obtain ⟨k,hk,l,hl,he⟩ := coord_spec hp x
  rw [← level_torus_iff hp]
  constructor
  · intro h
    have ht := ((level_zero_integral (inv_mem hk)).mul h).mul (level_zero_integral (inv_mem hl))
    rw [zero_add,add_zero,← Units.val_mul, ← Units.val_mul] at ht
    rwa [show k⁻¹*x*l⁻¹ = torus π (coord hp x) by (conv_lhs => rw [he]); group] at ht
  · intro h
    have ht := ((level_zero_integral hk).mul h).mul (level_zero_integral hl)
    rwa [zero_add,add_zero,← Units.val_mul, ← Units.val_mul,← he] at ht

def Bounded (R : ℤ) (x : GeneralLinear n F) := ∀ i, |coord hp x i| ≤ R

lemma bounded_iff {R : ℤ} {x : GeneralLinear n F} : Bounded hp R x ↔
    Level (valuation F) π (-R) x.val ∧ Level (valuation F) π (-R) (x⁻¹).val := by
  rw [level_coord_iff hp,level_coord_iff hp, coord_inv]
  simp only [Pi.neg_apply, Function.comp_apply, Fin.revPerm_apply, neg_le_neg_iff]
  exact ⟨fun h => ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i.rev)).2⟩,
    fun ⟨h,h'⟩ i => abs_le.mpr ⟨h i,by simpa using h' i.rev⟩⟩

variable {hp}
lemma Bounded.inv {R : ℤ} {x : GeneralLinear n F} (h : Bounded hp R x) : Bounded hp R x⁻¹ := by
  rw [bounded_iff, inv_inv, and_comm]
  exact (bounded_iff hp).mp h

lemma Bounded.mul {R S : ℤ} {x y : GeneralLinear n F} (h : Bounded hp R x)
    (h' : Bounded hp S y) : Bounded hp (R+S) (x*y) := by
  rw [bounded_iff] at h h' ⊢
  rw [neg_add, _root_.mul_inv_rev]
  exact ⟨h.1.mul h'.1, by rw [add_comm]; exact h'.2.mul h.2⟩

variable (hp)
lemma tail_integral {x y : GeneralLinear n F} (hy : Level (valuation F) π 0 y.val) (k : ℕ) :
    tailSum (coord hp x) k ≤ tailSum (coord hp (y*x)) k := by
  obtain ⟨p,hp',q,hq,h⟩ := coord_spec hp x
  obtain ⟨l,hl,r,hr,he⟩ := coord_spec hp (y*x)
  have ha := ((level_zero_integral (inv_mem hl)).mul hy).mul (level_zero_integral hp')
  simp only [zero_add,Level,zpow_zero] at ha
  refine tailSum_le_of_eq hp (coord_anti hp x) (P := l⁻¹.val * y.val * p.val)
    (fun i j => (Valuation.mem_integer_iff _ _).mpr (ha i j)) (entry_mem_of_mem (mul_mem hq (inv_mem hr))) ?_ k
  have hh : torus π (coord hp (y*x)) = l⁻¹ * y * p * torus π (coord hp x) * (q*r⁻¹) := by
    calc _ = l⁻¹ * (y*x) * r⁻¹ := by (conv_rhs => rw [he]); group
         _ = _ := by (conv_lhs => rw [h]); group
  rw [hh]
  rfl

lemma tail_shift (x : GeneralLinear n F) (s : ℤ) (k : ℕ) :
    tailSum (coord hp (x * shift π n s)) k = tailSum (coord hp x) k + ↑(n-k)*s := by
  rw [← sum_tailIndex, ← sum_tailIndex (coord hp x),coord_shift,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]

variable {hp}
lemma Bounded.tail_le {R : ℤ} {g : GeneralLinear n F} (hg : Bounded hp R g) (hR : 0 ≤ R)
    (x : GeneralLinear n F) (k : ℕ) : tailSum (coord hp x) k ≤ tailSum (coord hp (g*x)) k + n*R := by
  have hs : Level (valuation F) π R (shift π n R).val := (level_torus_iff hp).mpr (fun _ => le_rfl)
  have hy : Level (valuation F) π 0 (g * shift π n R).val := by
    have h := ((bounded_iff hp).mp hg).1.mul hs
    rwa [neg_add_cancel] at h
  have he := tail_integral hp (x := x) hy k
  rw [mul_assoc, shift_comm, ← mul_assoc,tail_shift] at he
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by omega) hR) _)

lemma Bounded.tail {R : ℤ} {g : GeneralLinear n F} (hg : Bounded hp R g) (hR : 0 ≤ R)
    (x : GeneralLinear n F) (k : ℕ) :
    |tailSum (coord hp (g*x)) k - tailSum (coord hp x) k| ≤ n*R := by
  have h := hg.tail_le hR x k
  have he := hg.inv.tail_le hR (g*x) k
  rw [inv_mul_cancel_left] at he
  rw [abs_le]; omega

lemma Bounded.left {R : ℤ} {g : GeneralLinear n F} (hg : Bounded hp R g) (hR : 0 ≤ R)
    (x : GeneralLinear n F) (i : Fin n) :
    |coord hp (g*x) i - coord hp x i| ≤ 2*n*R := by
  have h := abs_le.mp (hg.tail hR x i)
  have he := abs_le.mp (hg.tail hR x (i.val+1))
  rw [apply_eq_tailSum_sub (coord hp (g*x)) i, apply_eq_tailSum_sub (coord hp x) i,
    abs_le, mul_assoc]
  omega

lemma Bounded.right {R : ℤ} {g : GeneralLinear n F} (hg : Bounded hp R g) (hR : 0 ≤ R)
    (x : GeneralLinear n F) (i : Fin n) :
    |coord hp (x*g) i - coord hp x i| ≤ 2*n*R := by
  have h := hg.inv.left hR x⁻¹ i.rev
  rw [← _root_.mul_inv_rev,coord_inv,coord_inv] at h
  simp only [Pi.neg_apply, Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] at h
  rwa [neg_sub_neg,abs_sub_comm] at h

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open Matrix GeneralLinear GeneralLinear.Iwasawa ValuativeRel

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
  (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x)

abbrev theta (n : ℕ) := (quasiSplitInvolution n c hc).inverseUnits

lemma theta_twice (x : GeneralLinear n E) : theta c hc n (theta c hc n x) = x := by
  let σ := quasiSplitInvolution n c hc
  change σ.units ((σ.units x⁻¹)⁻¹) = x
  rw [← AlgebraInvolution.units_inv, inv_inv, AlgebraInvolution.units_units]

lemma theta_entry (x : GeneralLinear n E) (i j : Fin n) :
    theta c hc n x i j = c (x⁻¹ j.rev i.rev) := by
  have he (A : Matrix (Fin n) (Fin n) E) : (ClozelPadicPlace.antidiagonal (E := E) n * A) i j.rev = A i.rev j.rev := by
    simp [Matrix.mul_apply, ClozelPadicPlace.antidiagonal, ite_mul]
  change (ClozelPadicPlace.antidiagonal (E := E) n * (x⁻¹.val.map c)ᵀ * ClozelPadicPlace.antidiagonal (E := E) n) i j = _
  conv_lhs => rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single j.rev]
  · rw [he]
    simp [ClozelPadicPlace.antidiagonal]
  · intro l _ hl
    have hl' : j ≠ l.rev := by intro e; exact hl (by rw [e,Fin.rev_rev])
    simp [ClozelPadicPlace.antidiagonal,hl']
  · simp

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [TopologicalSpace k]
  [IsModuleTopology k E]
  {π : Eˣ} (hp : IsUniformizingElement (valuation E) π)

include hc in
lemma val_c (x : E) : valuation E (c x) = valuation E x := by
  have he : valuation E (c (c x)) ≤ valuation E (c x) ↔ valuation E (c x) ≤ valuation E x :=
    LocalField.valuation_le_map_iff c.toRingEquiv
      (IsModuleTopology.continuous_of_linearMap c.toLinearMap)
      (IsModuleTopology.continuous_of_linearMap c.symm.toLinearMap) (c x) x
  rw [hc x] at he
  exact le_antisymm ((le_total _ _).elim id he.mp) ((le_total _ _).elim id he.mpr)

lemma theta_level {s : ℤ} {x : GeneralLinear n E} (h : Level (valuation E) π s x⁻¹.val) :
    Level (valuation E) π s (theta c hc n x).val := by
  intro i j
  rw [theta_entry, val_c c hc]
  exact h _ _

lemma theta_integral {x : GeneralLinear n E} (h : x ∈ integral E n) :
    theta c hc n x ∈ integral E n := by
  rw [integral_iff_level (π := (1 : Eˣ))] at h ⊢
  rw [← map_inv]
  exact ⟨theta_level c hc h.2, theta_level c hc (by rw [inv_inv]; exact h.1)⟩

lemma theta_principal {x : GeneralLinear n E} {r : ℕ+} (h : x ∈ (principal hp n r).1) :
    theta c hc n x ∈ (principal hp n r).1 := by
  have hi := (mem_principal hp r).mp ((principal hp n r).1.inv_mem h)
  rw [mem_principal]
  intro i j
  have he : (1 : Matrix (Fin n) (Fin n) E) i j = c ((1 : Matrix (Fin n) (Fin n) E) j.rev i.rev) := by
    simp [Matrix.one_apply, eq_comm]
  rw [Matrix.sub_apply, theta_entry, he, ← map_sub, val_c c hc]
  exact hi _ _

lemma theta_torus (a : Fin n → ℤ) :
    ∃ D ∈ integral E n, theta c hc n (torus π a) = torus π (-(a ∘ Fin.revPerm)) * D := by
  let f := fun i : Fin n => π ^ a i.rev * (Units.map c.toRingEquiv.toMonoidHom (π ^ a i.rev))⁻¹
  have hf (i : Fin n) : valuation E (f i : E) = 1 := by
    unfold f
    rw [Units.val_mul, Units.val_inv_eq_inv_val,Units.coe_map]
    change valuation E ((↑(π ^ a i.rev : Eˣ) : E) * (c (↑(π ^ a i.rev : Eˣ)))⁻¹) = 1
    rw [map_mul,map_inv₀,val_c c hc, mul_inv_cancel₀ (valuation_pos _ _).ne']
  refine ⟨diagonalUnits f,?_,?_⟩
  · cases n with
    | zero => rw [eq_one_of_rank_zero E (diagonalUnits f)]; exact one_mem _
    | succ m => exact diagonalUnits_mem _ f hf
  · apply GeneralLinearGroup.ext
    intro i j
    rw [theta_entry,torus_inv_val,Units.val_mul,torus_val,diagonal_mul]
    change c _ = _ * (diagonal fun i => (f i : E)) i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq,diagonal_apply_eq]
      simp only [Pi.neg_apply,Function.comp_apply,Fin.revPerm_apply, _root_.zpow_neg, f,
        Units.val_inv_eq_inv_val,Units.val_mul,map_inv₀,Units.coe_map]
      rw [inv_mul_cancel_left₀ (Units.ne_zero _)]
      rfl
    have he : j.rev ≠ i.rev := fun h => hij (by simpa using congrArg Fin.rev h.symm)
    rw [diagonal_apply_ne _ he,diagonal_apply_ne _ hij,map_zero,mul_zero]

lemma theta_coord (x : GeneralLinear n E) :
    coord hp (theta c hc n x) = -(coord hp x ∘ Fin.revPerm) := by
  obtain ⟨k,hk,l,hl,he⟩ := coord_spec hp x
  obtain ⟨D,hD,h⟩ := theta_torus (π := π) c hc (coord hp x)
  refine coord_eq hp ?_ (theta_integral c hc hk) (mul_mem hD (theta_integral c hc hl)) ?_
  · intro i j hij
    exact neg_le_neg (coord_anti hp x (Fin.rev_le_rev.mpr hij))
  conv_lhs => rw [he,map_mul,map_mul,h]
  simp only [mul_assoc]

lemma theta_height (x : GeneralLinear n E) : height hp (theta c hc n x) = height hp x := by
  rw [height,theta_coord,height,← energy_perm (coord hp x) Fin.revPerm]
  simp only [energy, Pi.neg_apply, neg_sub_neg]
  exact Finset.sum_comm

lemma theta_degree (x : GeneralLinear n E) : degree hp (theta c hc n x) = -degree hp x := by
  simp only [degree, theta_coord, Pi.neg_apply, Function.comp_apply, Finset.sum_neg_distrib,
    Equiv.sum_comp Fin.revPerm (coord hp x)]

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel Finset

variable {n : ℕ}

lemma energy_increase {a b : Fin n → ℤ} {R S : ℤ} (ha : ∀ i, |a i| ≤ R)
    (hb : ∀ i, |b i - a i| ≤ S) : energy b - energy a ≤ n*n*(2*S*(4*R+2*S)) := by
  have he (i j : Fin n) : (b i - b j)^2 - (a i - a j)^2 ≤ 2*S*(4*R+2*S) := by
    have := abs_le.mp (ha i)
    have := abs_le.mp (ha j)
    have := abs_le.mp (hb i)
    have := abs_le.mp (hb j)
    rw [sq_sub_sq]
    apply le_trans (le_abs_self _)
    rw [abs_mul, mul_comm |b i - b j + (a i - a j)|]
    exact mul_le_mul (abs_le.mpr (by omega)) (abs_le.mpr (by omega)) (abs_nonneg _) (by omega)
  simp only [energy,← sum_sub_distrib]
  calc _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (2*S*(4*R+2*S)) :=
        sum_le_sum (fun i _ => sum_le_sum fun j _ => he i j)
       _ = _ := by simp [mul_assoc]

lemma spread_coord {b : Fin n → ℤ} {S : ℤ} (h : ∀ i j, b i - b j ≤ S) (i : Fin n) :
    |b i| ≤ S + |∑ j, b j| := by
  have hn : (1 : ℤ) ≤ n := by have := i.isLt; omega
  have he : |∑ j, b j| ≤ (n : ℤ) * |∑ j, b j| := le_mul_of_one_le_left (abs_nonneg _) hn
  have hl := sum_le_sum (s := univ) (fun j _ => h j i)
  have hr := sum_le_sum (s := univ) (fun j _ => h i j)
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl hr
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < n by omega)
  rw [mul_add]
  have := abs_le.mp (le_refl |∑ j, b j|)
  rcases le_total 0 (b i) with hpos | hneg
  · rw [abs_of_nonneg hpos]; omega
  rw [abs_of_nonpos hneg,mul_neg]; omega

private lemma root_bound {x M N : ℤ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (h : x^2 - |x| ≤ M * N^2) : |x| ≤ (M+1)*N := by
  by_contra! hlt
  have he : M * N^2 ≤ ((M+1)*N)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _) 
  have hf : (M+1)*N ≤ |x|-1 := by omega
  have ht := pow_le_pow_left₀ (by positivity) hf 2
  rw [← sq_abs x] at h
  nlinarith [mul_nonneg hM (show 0 ≤ N by omega)]

variable {E : Type} [Field E] [ValuativeRel E] {π : Eˣ} (hp : IsUniformizingElement (valuation E) π)

lemma degree_mul (x y : GeneralLinear n E) : degree hp (x*y) = degree hp x + degree hp y := by
  have hz := valuation_pos (valuation E) π
  apply (zpow_right_strictAnti₀ hz hp.1).injective
  unfold degree
  dsimp only
  rw [zpow_add₀ hz.ne',← det_coord, ← det_coord, ← det_coord,Units.val_mul,Matrix.det_mul,map_mul]

lemma degree_inv (x : GeneralLinear n E) : degree hp x⁻¹ = - degree hp x := by
  simp only [degree, coord_inv, Pi.neg_apply, Function.comp_apply, Finset.sum_neg_distrib,
    Equiv.sum_comp Fin.revPerm (coord hp x)]

variable {hp}
lemma Bounded.degree_le {R : ℤ} {x : GeneralLinear n E} (h : Bounded hp R x) :
    |degree hp x| ≤ n * R := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

variable {k : Type} [Field k] [Algebra k E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [TopologicalSpace k] [IsModuleTopology k E] (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x)

lemma theta_bounded {x : GeneralLinear n E} {R : ℤ} (h : Bounded hp R x) :
    Bounded hp R (theta c hc n x) := by
  intro i
  rw [theta_coord, Pi.neg_apply, abs_neg]
  exact h _

/-- Coefficient for a displacement bound linear in the square root of the depth. -/
def distCoeff (n R : ℕ) :=
  let S := 2*n*R
  n*n*(2*S*(4*n+2*S)) + 1 + (2*n+n*R)

theorem distance {x : Vertex hp n} {g : GeneralLinear n E} {R N r : ℕ}
    (hg : Bounded hp R g) (hx : x ∈ ball hp n (n*r)) (hN : 1 ≤ N) (hr : r ≤ N^2)
    (he : ∀ i j, let y := g * theta c hc n (rep x); let b := coord hp (y⁻¹ * rep x)
      (b i - b j)^2 - |b i - b j| ≤ height hp y - cost x) :
    Bounded hp ((distCoeff n R : ℤ) * N) ((rep x)⁻¹ * g * theta c hc n (rep x)) := by
  let X := rep x
  let y := g * theta c hc n X
  let b := coord hp (y⁻¹ * X)
  let S : ℤ := 2*n*R
  let M : ℤ := n*n*(2*S*(4*n+2*S))
  have hS : 0 ≤ S := by unfold S; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hN' : (1:ℤ) ≤ N := by omega
  have hx' : Bounded hp ((n : ℤ) * r) X := by
    rw [mem_ball] at hx
    simpa only [Nat.cast_mul,Bounded,X] using hx
  have hh : height hp y - cost x ≤ M * (N : ℤ)^2 := by
    have ha := energy_increase (theta_bounded c hc hx') (hg.left (by positivity) (theta c hc n X))
    change height hp y - height hp (theta c hc n X) ≤ _ at ha
    rw [theta_height] at ha
    refine ha.trans ?_
    unfold M
    rw [mul_assoc _ (2*S*_),mul_assoc (2*S)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul, mul_assoc 4 _ ((N : ℤ)^2)]
    exact add_le_add (by gcongr; exact_mod_cast hr) (le_mul_of_one_le_right (by positivity)
      (by nlinarith))
  have hs (i j : Fin n) : b i - b j ≤ (M+1)*N :=
    (le_abs_self _).trans (root_bound hM hN' ((he i j).trans hh))
  have hd : |degree hp (y⁻¹ * X)| ≤ 2*n+n*(R:ℤ) := by
    by_cases hn : n = 0
    · subst n; simp [degree]
    have : NeZero n := ⟨hn⟩
    have hx'' := rep_degree x
    change 0 ≤ degree hp X ∧ degree hp X < n at hx''
    unfold y
    rw [degree_mul,degree_inv,degree_mul,theta_degree,abs_le]
    have := abs_le.mp hg.degree_le
    omega
  have ht : Bounded hp ((distCoeff n R : ℤ) * N) (y⁻¹*X) := by
    intro i
    refine (spread_coord hs i).trans ((add_le_add_right hd _).trans ?_)
    have ht : (distCoeff n R : ℤ) = M+1+(2*n+n*(R:ℤ)) := by
      simp [distCoeff,M,S]
    rw [ht, add_mul (M+1)]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hN')
  simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc, y, X] using ht.inv

end Langlands.Shimura.ClozelPadicPlace.Lattice

set_option maxHeartbeats 600000
namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel HarishChandraSchwartz

variable {k E : Type} [Field k] [Field E] [Algebra k E] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] [TopologicalSpace k] [IsModuleTopology k E]
  {π : Eˣ} (hp : IsUniformizingElement (valuation E) π) {n : ℕ}
  (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n E) V)
  (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
  (hA : ∀ x, A * ρ x = ρ (theta c hc n x) * A) {d : ℕ+} (hd : 3 ≤ (d : ℤ))

include hA in
lemma stable_average (r : ℕ+) : avg ρ hρ (principal hp n r) * A * avg ρ hρ (principal hp n r) =
    A * avg ρ hρ (principal hp n r) := by
  rw [mul_assoc]
  ext v
  apply Compact.averageMap_id ρ hρ.1 (principal hp n r).1 (principal hp n r).2
    ((A * avg ρ hρ (principal hp n r)) v)
  intro g
  have he : ρ g.val * (A * avg ρ hρ (principal hp n r)) = A * avg ρ hρ (principal hp n r) := by
    have ht := hA (theta c hc n g.val)
    rw [theta_twice] at ht
    rw [← mul_assoc, ← ht, mul_assoc, avg_left ρ hρ _ (theta_principal c hc hp g.property)]
  exact DFunLike.congr_fun he v

lemma avg_translate (r : ℕ+) (x : GeneralLinear n E) :
    ρ x⁻¹ * avg ρ hρ (groupAt hp r x) = avg ρ hρ (principal hp n r) * ρ x⁻¹ := by
  have h := avg_conj ρ hρ (groupAt hp r x) x⁻¹
  rw [groupAt, CompactOpenSubgroup.conj_mul, inv_mul_cancel, CompactOpenSubgroup.conj_one] at h
  exact h.symm

include hA in
lemma avg_twist (r : ℕ+) (g x : GeneralLinear n E) :
    avg ρ hρ (groupAt hp r (g*theta c hc n x)) * (ρ g * A) * avg ρ hρ (groupAt hp r x) =
      (ρ g * A) * avg ρ hρ (groupAt hp r x) := by
  have he : avg ρ hρ (groupAt hp r x) = ρ x * avg ρ hρ (principal hp n r) * ρ x⁻¹ := by
    rw [← avg_conj, mul_assoc, ← map_mul, mul_inv_cancel,map_one,mul_one]
    rfl
  rw [he]
  have he' : (ρ g * A) * ρ x = ρ (g*theta c hc n x) * A := by
    rw [map_mul,mul_assoc,hA,mul_assoc]
  rw [← mul_assoc (ρ g * A), ← mul_assoc (ρ g * A), he',
    mul_assoc _ (ρ g * A), ← mul_assoc (ρ g * A), ← mul_assoc (ρ g * A), he']
  unfold groupAt
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, avg_conj, mul_assoc _ _ A,
    mul_assoc _ _ (avg _ _ _), stable_average hp c hc ρ hρ A hA]
  simp only [mul_assoc]

include hA hd in
theorem diagonal_bound {g : GeneralLinear n E} {R N r : ℕ} (hg : Bounded hp R g)
    {x : Vertex hp n} (hx : x ∈ ball hp n (n*r)) (hN : 1 ≤ N) (hr : r ≤ N^2)
    (hne : blockTrace (proj hp ρ hρ hd x) (ρ g ∘ₗ A) ≠ 0) :
    Bounded hp ((distCoeff n R : ℤ) * N) ((rep x)⁻¹ * g * theta c hc n (rep x)) := by
  refine distance c hc hg hx hN hr (block_displacement hp ρ hρ hd _ ?_)
  intro h
  apply hne
  apply blockTrace_zero
  let S := splitAt hp ρ hρ hd
  let T := ρ g * A
  let y := g * theta c hc n (rep x)
  have he : avg ρ hρ (groupAt hp d y) * T * S.e x = T * S.e x :=
    avg_twist hp c hc ρ hρ A hA d g (rep x)
  change S.block x * T * S.block x = 0
  calc _ = S.block x * (T * S.e x) * S.block x := by simp only [mul_assoc, S.block_left]
       _ = 0 := by rw [← he, ← mul_assoc, ← mul_assoc, h,zero_mul,zero_mul,zero_mul]

end Langlands.Shimura.ClozelPadicPlace.Lattice
