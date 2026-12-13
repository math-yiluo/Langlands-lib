import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Blocks
import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Displacement
import Mathlib.Data.Set.Finite.List

/-!
# Exponential growth bound for individual traces
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open Finset

variable {V : Type} [AddCommGroup V] [Module ℂ V] (P : finiteRankEnd V)

abbrev rank := Module.finrank ℂ P.val.range

def compressed (T : Module.End ℂ V) : Module.End ℂ P.val.range :=
  P.val.rangeRestrict.comp (T.comp P.val.range.subtype)

def coeff (T : Module.End ℂ V) : Matrix (Fin (rank P)) (Fin (rank P)) ℂ :=
  LinearMap.toMatrix (Module.finBasis ℂ P.val.range) (Module.finBasis ℂ P.val.range) (compressed P T)

def size (T : Module.End ℂ V) := ∑ i, ∑ j, ‖coeff P T i j‖

lemma size_nonneg (T : Module.End ℂ V) : 0 ≤ size P T := by unfold size; positivity

lemma trace_le_size (T : Module.End ℂ V) :
    ‖LinearMap.trace ℂ P.val.range (compressed P T)‖ ≤ size P T := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ P.val.range)]
  change ‖∑ i, coeff P T i i‖ ≤ _
  apply (norm_sum_le _ _).trans
  exact sum_le_sum (fun i _ => single_le_sum (f := fun j => ‖coeff P T i j‖)
    (fun _ _ => norm_nonneg _) (mem_univ i))

lemma size_congr {T S : Module.End ℂ V} (h : P.val * T * P.val = P.val * S * P.val) :
    size P T = size P S := by
  have he : compressed P T = compressed P S := by
    ext ⟨_,v,rfl⟩
    exact DFunLike.congr_fun h v
  unfold size coeff
  rw [he]

lemma size_mul (T S : Module.End ℂ V) : size P (T * P.val * S) ≤ size P T * size P S := by
  have he : coeff P (T * P.val * S) = coeff P T * coeff P S := by
    unfold coeff
    rw [← LinearMap.toMatrix_comp]
    rfl
  unfold size
  rw [he, sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_mul]
  calc _ ≤ ∑ j, ∑ k, ‖coeff P T i k‖ * ‖coeff P S k j‖ := by
        apply sum_le_sum
        intro j _
        rw [Matrix.mul_apply]
        simpa only [norm_mul] using norm_sum_le univ (fun k => coeff P T i k * coeff P S k j)
       _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro k _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => ∑ j, ‖coeff P S i j‖) (fun _ _ => by positivity) (mem_univ k))
          (norm_nonneg _)

lemma blockTrace_size (Q : finiteRankEnd V) (x y T : Module.End ℂ V)
    (hxy : x * P.val * y * Q.val = Q.val) :
    ‖blockTrace Q T‖ ≤ size P (y * Q.val * T * x) := by
  unfold blockTrace
  rw [FiniteRankEnd.trace_eq_of_factorization _ (P.val.rangeRestrict.comp (y * Q.val * T))
    (x.comp P.val.range.subtype) (by
      change Q.val * T = x * (P.val * (y * Q.val * T))
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc,hxy])]
  exact trace_le_size P (y * Q.val * T * x)

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel HarishChandraSchwartz

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {π : Eˣ} (hp : IsUniformizingElement (valuation E) π) {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n E) V)
  (hρ : IsAdmissible ρ) (d : ℕ+)

def base : finiteRankEnd V := ⟨_,avg_finite ρ hρ (principal hp n d)⟩

lemma base_idem : (base hp ρ hρ d).val * (base hp ρ hρ d).val = (base hp ρ hρ d).val :=
  avg_idem ρ hρ _

lemma base_move (g : GeneralLinear n E) :
    ρ g * (base hp ρ hρ d).val = avg ρ hρ (groupAt hp d g) * ρ g := (avg_conj ρ hρ _ _).symm

def mag (g : GeneralLinear n E) := size (base hp ρ hρ d) (ρ g)

lemma mag_pos (g : GeneralLinear n E) : 0 ≤ mag hp ρ hρ d g := size_nonneg _ _

lemma mag_product (g h : GeneralLinear n E)
    (hb : Between (principal hp n d) (groupAt hp d g) (groupAt hp d (g*h))) :
    mag hp ρ hρ d (g*h) ≤ mag hp ρ hρ d g * mag hp ρ hρ d h := by
  let P := base hp ρ hρ d
  apply le_trans _ (size_mul P (ρ g) (ρ h))
  apply le_of_eq
  apply size_congr
  have he : P.val * avg ρ hρ (groupAt hp d g) * avg ρ hρ (groupAt hp d (g*h)) =
      P.val * avg ρ hρ (groupAt hp d (g*h)) := avg_between ρ hρ _ _ _ hb
  change P.val * ρ (g*h) * P.val = P.val * (ρ g * P.val * ρ h) * P.val
  rw [show ρ g * P.val = _ from base_move hp ρ hρ d g, mul_assoc (avg _ _ _), ← map_mul]
  rw [mul_assoc P.val, mul_assoc P.val _ P.val, mul_assoc (avg _ _ _),
    show ρ (g*h) * P.val = _ from base_move hp ρ hρ d (g*h)]
  rw [← mul_assoc,← mul_assoc (avg _ _ _), ← mul_assoc, ← mul_assoc, he]

lemma mag_left {g : GeneralLinear n E} (hg : g ∈ integral E n) (h : GeneralLinear n E) :
    mag hp ρ hρ d (g*h) ≤ mag hp ρ hρ d g * mag hp ρ hρ d h := by
  apply mag_product
  have he : groupAt hp d g = principal hp n d := principal_integral_conj hp _ hg
  rw [he]
  exact fun z hz => ⟨z,hz,1,one_mem _,(mul_one _).symm⟩

lemma mag_right (g : GeneralLinear n E) {h : GeneralLinear n E} (hh : h ∈ integral E n) :
    mag hp ρ hρ d (g*h) ≤ mag hp ρ hρ d g * mag hp ρ hρ d h := by
  apply mag_product
  rw [groupAt_right hp _ _ hh]
  exact fun z hz => ⟨1,one_mem _,z,hz,(one_mul _).symm⟩

theorem mag_compact {C : Set (GeneralLinear n E)} (hC : IsCompact C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ g ∈ C, mag hp ρ hρ d g ≤ B := by
  let U := (principal hp n d).1
  let : DiscreteTopology (GeneralLinear n E ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  let q : GeneralLinear n E → GeneralLinear n E ⧸ U.toSubgroup := QuotientGroup.mk
  have hq : (q '' C).Finite := (hC.image QuotientGroup.continuous_mk).finite_of_discrete
  obtain ⟨B,hB⟩ := (hq.image (fun z => mag hp ρ hρ d z.out)).bddAbove
  refine ⟨max 1 B, le_max_left _ _, fun g hg => le_trans ?_ (le_max_right _ _)⟩
  let u := g⁻¹ * (q g).out
  have hu : u ∈ U := QuotientGroup.eq.mp (Quotient.out_eq (q g)).symm
  have he : mag hp ρ hρ d g = mag hp ρ hρ d (g*u) := by
    apply size_congr
    rw [map_mul,mul_assoc,mul_assoc _ (_ * _) _,mul_assoc (ρ g)]
    rw [show ρ u * (base hp ρ hρ d).val = _ from avg_left ρ hρ (principal hp n d) hu]
    rfl
  rw [he,show g*u = _ from mul_inv_cancel_left g (q g).out]
  exact hB ⟨q g,⟨g,hg,rfl⟩,rfl⟩

variable {d} (hd : 3 ≤ (d : ℤ))
include hd in
lemma mag_step (a b : Fin n → ℤ) (s : ℤ) (ha : ∀ i, a i+s = 0 ∨ a i+s = 1)
    (hb : ∀ i j, a i < a j → b i < b j) :
    mag hp ρ hρ d (torus π b) ≤ mag hp ρ hρ d (torus π a) * mag hp ρ hρ d (torus π (b-a)) := by
  have he : torus π a * torus π (b-a) = torus π b := by rw [← tadd,add_sub_cancel]
  refine (congrArg (mag hp ρ hρ d) he.symm).le.trans (mag_product hp ρ hρ d _ _ ?_)
  rw [he]
  have h := step_between hp (s := d) (r := d) (by omega) 1 (a + fun _ => s) b ha
    (fun i j hij => by
      simp only [Pi.add_apply,add_lt_add_iff_right] at hij
      have := hb i j hij; omega)
  rw [one_mul,one_mul,tadd,← shift,groupAt_shift,groupAt,CompactOpenSubgroup.conj_one] at h
  exact h

include hd in
lemma mag_torus {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ a ∈ box n 1, mag hp ρ hρ d (torus π a) ≤ B) (m : ℕ)
    (a : Fin n → ℤ) (ha : ∀ i, |a i| ≤ m) : mag hp ρ hρ d (torus π a) ≤ B^(2*m+1) := by
  induction m generalizing a with
  | zero =>
    simp only [mul_zero,zero_add,pow_one]
    exact hb _ (mem_box.mpr fun i => (ha i).trans (by norm_num))
  | succ m ih =>
    let p : Fin n → ℤ := fun i => if 0 < a i then 1 else 0
    let q : Fin n → ℤ := fun i => if a i < 0 then -1 else 0
    have hp' := mag_step hp ρ hρ hd p a 0 (fun i => by unfold p; split <;> simp)
      (fun i j h => by unfold p at h; split_ifs at h <;> omega)
    have hq := mag_step hp ρ hρ hd q (a-p) 1 (fun i => by unfold q; split <;> simp)
      (fun i j h => by
        simp only [Pi.sub_apply,p,q] at h ⊢
        split_ifs at * <;> omega)
    have hw : ∀ i, |(a-p-q) i| ≤ m := by
      intro i
      have := abs_le.mp (ha i)
      simp only [Pi.sub_apply,p,q,abs_le]
      split_ifs <;> omega
    have h1 := hb p (mem_box.mpr fun i => by unfold p; split <;> norm_num)
    have h2 := hb q (mem_box.mpr fun i => by unfold q; split <;> norm_num)
    have h0 : 0 ≤ B := by linarith
    calc _ ≤ B * (B * B^(2*m+1)) := hp'.trans (mul_le_mul h1
          (hq.trans (mul_le_mul h2 (ih _ hw) (mag_pos _ _ _ _ _) h0)) (mag_pos _ _ _ _ _) h0)
         _ = _ := by rw [show 2*m.succ+1 = 2*m+1+1+1 by omega, pow_succ, pow_succ]; ring

include hd in
theorem mag_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ (m : ℕ) (g : GeneralLinear n E),
    Bounded hp m g → mag hp ρ hρ d g ≤ B^(2*m+3) := by
  obtain ⟨B,hB,hb⟩ := mag_compact hp ρ hρ d ((isCompact_integralRange E n).union
    (((box n 1).finite_toSet.image (torus π)).isCompact))
  refine ⟨B,hB,?_⟩
  intro m g hg
  obtain ⟨k,hk,l,hl,he⟩ := coord_spec hp g
  have ht := mag_torus hp ρ hρ hd hB (fun a ha => hb _ (Or.inr ⟨a,ha,rfl⟩)) m _ hg
  have h0 : 0 ≤ B := zero_le_one.trans hB
  rw [he]
  calc _ ≤ B * B^(2*m+1) * B := (mag_right hp ρ hρ d _ hl).trans (mul_le_mul
        ((mag_left hp ρ hρ d hk _).trans (mul_le_mul (hb _ (Or.inl hk)) ht (mag_pos _ _ _ _ _) h0))
        (hb _ (Or.inl hl)) (mag_pos _ _ _ _ _) (by positivity))
       _ = _ := by rw [show 2*m+3 = 2*m+1+1+1 by omega,pow_succ,pow_succ]; ring

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel HarishChandraSchwartz

variable {E : Type} [Field E] [ValuativeRel E] {π : Eˣ} {hp : IsUniformizingElement (valuation E) π}
  {n : ℕ}

def move (g : GeneralLinear n E) (x : Vertex hp n) := vertex hp (g * rep x)

lemma move_vertex (g x : GeneralLinear n E) : move g (vertex hp x) = vertex hp (g*x) := by
  obtain ⟨k,hk,h⟩ := rep_vertex (hp := hp) x
  rw [move,h, ← mul_assoc, vertex_right hp _ hk,normalized,← mul_assoc,vertex_shift]

lemma move_injective (g : GeneralLinear n E) : Function.Injective (move (hp := hp) g) := by
  apply Function.LeftInverse.injective (g := move g⁻¹)
  intro x
  unfold move
  change move g⁻¹ (vertex hp _) = x
  rw [move_vertex,inv_mul_cancel_left,vertex_rep]

lemma move_neighbor {x z : Vertex hp n} (h : Neighbor x z) :
    Neighbor (vertex hp 1) (move (rep x)⁻¹ z) := by
  obtain ⟨k,hk,a,ha,rfl⟩ := h
  have he : rep (vertex hp (1 : GeneralLinear n E)) ∈ integral E n := by
    obtain ⟨l,hl,he⟩ := rep_vertex (hp := hp) (1 : GeneralLinear n E)
    have he' : coord hp (1 : GeneralLinear n E) = 0 :=
      coord_eq hp (fun _ _ _ => le_rfl) (one_mem _) (one_mem _) (by simp [tzero])
    simpa [he,normalized,degree,he', shift_zero] using hl
  refine ⟨_,mul_mem (inv_mem he) hk,a,ha,?_⟩
  rw [mul_inv_cancel_left,move_vertex,← mul_assoc,inv_mul_cancel_left]

private lemma finite_lists {α : Type} {S : Set α} (hS : S.Finite) :
    {l : List α | l.Nodup ∧ ∀ x ∈ l, x ∈ S}.Finite := by
  classical
  let : Finite S := hS
  apply ((List.finite_length_le S hS.toFinset.card).image (List.map Subtype.val)).subset
  rintro l ⟨hn,hs⟩
  refine ⟨l.attachWith (· ∈ S) hs,?_,by simp⟩
  change (l.attachWith _ hs).length ≤ _
  rw [List.length_attachWith,← List.toFinset_card_of_nodup hn]
  exact Finset.card_le_card (by intro a ha; simpa using hs a (List.mem_toFinset.mp ha))

variable [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n E) V)
  (hρ : IsAdmissible ρ) {d : ℕ+} (hd : 3 ≤ (d : ℤ))

def centered (hd : 3 ≤ (d : ℤ)) (x : Vertex hp n) :=
  ρ (rep x)⁻¹ * (proj hp ρ hρ hd x).val * ρ (rep x)

include hd in
lemma move_e (g : GeneralLinear n E) (x : Vertex hp n) :
    ρ g * (splitAt hp ρ hρ hd).e x = (splitAt hp ρ hρ hd).e (move g x) * ρ g := by
  change ρ g * avg ρ hρ (groupAt hp d (rep x)) = avg ρ hρ (groupAt hp d (rep (vertex hp _))) * ρ g
  rw [groupAt_vertex,groupAt,groupAt, ← CompactOpenSubgroup.conj_mul, avg_conj]

include hd in
lemma move_remove (g : GeneralLinear n E) (l : List (Vertex hp n)) :
    ρ g * (splitAt hp ρ hρ hd).remove l = (splitAt hp ρ hρ hd).remove (l.map (move g)) * ρ g := by
  induction l with
  | nil => simp [Splitting.remove]
  | cons x l ih =>
    let S := splitAt hp ρ hρ hd
    change ρ g * ((1 - S.e x) * S.remove l) = (1 - S.e (move g x)) * S.remove (l.map (move g)) * ρ g
    have he : ρ g * S.e x = S.e (move g x) * ρ g := move_e ρ hρ hd _ _
    rw [← mul_assoc,mul_sub,mul_one,he,sub_mul,mul_assoc (S.e _),ih,sub_mul,one_mul,
      sub_mul,mul_assoc]

variable (hp)
include hd in
theorem centered_finite : (Set.range (centered (hp := hp) ρ hρ hd)).Finite := by
  let S := splitAt hp ρ hρ hd
  let o := vertex hp (1 : GeneralLinear n E)
  apply ((finite_lists (finite_neighbors o)).image (fun l => S.e o * S.remove l)).subset
  rintro _ ⟨x,rfl⟩
  let g := (rep x)⁻¹
  refine ⟨(earlier x).map (move g),⟨?_,?_⟩,?_⟩
  · apply List.Nodup.map (move_injective _)
    exact Finset.nodup_toList _
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact move_neighbor (mem_earlier.mp hz).1
  · change S.e o * S.remove _ = ρ g * (S.e x * S.remove (earlier x)) * ρ (rep x)
    have he : ρ g * S.e x = S.e o * ρ g := by
      have hm : move g x = o := by unfold move g; rw [inv_mul_cancel]
      rw [← hm]
      exact move_e ρ hρ hd _ _
    have hr : ρ g * S.remove (earlier x) = S.remove ((earlier x).map (move g)) * ρ g :=
      move_remove ρ hρ hd _ _
    rw [← mul_assoc (ρ g),he,mul_assoc (S.e o),hr,← mul_assoc, mul_assoc _ (ρ g),
      ← map_mul,show g * rep x = 1 from inv_mul_cancel _,map_one,mul_one]

include hd in
lemma centered_right (x : Vertex hp n) :
    centered ρ hρ hd x * (base hp ρ hρ d).val = centered ρ hρ hd x := by
  have he : (proj hp ρ hρ hd x).val * avg ρ hρ (groupAt hp d (rep x)) = (proj hp ρ hρ hd x).val :=
    (splitAt hp ρ hρ hd).block_right _
  rw [centered,mul_assoc,base_move,← mul_assoc, mul_assoc (ρ (rep x)⁻¹), he]

include hd in
lemma centered_trace (x : Vertex hp n) (T : Module.End ℂ V) :
    ‖blockTrace (proj hp ρ hρ hd x) T‖ ≤
      size (base hp ρ hρ d) (centered ρ hρ hd x * (ρ (rep x)⁻¹ * T * ρ (rep x))) := by
  have he : ρ (rep x) * (base hp ρ hρ d).val * ρ (rep x)⁻¹ * (proj hp ρ hρ hd x).val =
      (proj hp ρ hρ hd x).val := by
    rw [base_move, mul_assoc (avg _ _ _), ← map_mul, mul_inv_cancel,map_one,mul_one]
    exact (splitAt hp ρ hρ hd).block_left _
  rw [centered, ← mul_assoc, ← mul_assoc, mul_assoc _ (ρ (rep x)), ← map_mul,
    mul_inv_cancel,map_one,mul_one]
  exact blockTrace_size _ _ _ _ _ he

variable {k : Type} [Field k] [Algebra k E] [TopologicalSpace k] [IsModuleTopology k E]
  (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x) (A : Module.End ℂ V)
  (hA : ∀ x, A * ρ x = ρ (theta c hc n x) * A)

include hA hd in
lemma trace_product (x : Vertex hp n) (g : GeneralLinear n E) :
    ‖blockTrace (proj hp ρ hρ hd x) (ρ g ∘ₗ A)‖ ≤
      size (base hp ρ hρ d) (centered ρ hρ hd x) *
        (mag hp ρ hρ d ((rep x)⁻¹*g*theta c hc n (rep x)) * size (base hp ρ hρ d) A) := by
  let P := base hp ρ hρ d
  let t := (rep x)⁻¹ * g * theta c hc n (rep x)
  let Q := centered ρ hρ hd x
  have he : ρ (rep x)⁻¹ * (ρ g ∘ₗ A) * ρ (rep x) = ρ t * A := by
    change ρ (rep x)⁻¹ * (ρ g * A) * ρ (rep x) = _
    unfold t
    rw [map_mul,map_mul,mul_assoc,mul_assoc,hA]
    simp only [mul_assoc]
  refine (centered_trace hp ρ hρ hd x _).trans ?_
  rw [he]
  have he' : P.val * A * P.val = A * P.val := stable_average hp c hc ρ hρ A hA d
  have hq : Q * P.val = Q := centered_right hp ρ hρ hd x
  have hh : size P (ρ t * A) ≤ mag hp ρ hρ d t * size P A := by
    refine le_trans (le_of_eq (size_congr P ?_)) (size_mul P (ρ t) A)
    simp only [mul_assoc] at he' ⊢
    rw [he']
  have hs := size_mul P Q (ρ t * A)
  rw [hq] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hh (size_nonneg _ _))

include hA hd in
theorem block_growth : ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧
    ∀ (m : ℕ) (g : GeneralLinear n E) (x : Vertex hp n),
      Bounded hp m ((rep x)⁻¹*g*theta c hc n (rep x)) →
        ‖blockTrace (proj hp ρ hρ hd x) (ρ g ∘ₗ A)‖ ≤ C * B^(2*m+3) := by
  obtain ⟨B,hB,hb⟩ := mag_bound hp ρ hρ hd
  let P := base hp ρ hρ d
  obtain ⟨C,hC⟩ := ((centered_finite hp ρ hρ hd).image (size P)).bddAbove
  refine ⟨B,max 1 (C*size P A),hB,le_max_left _ _,?_⟩
  intro m g x hm
  have hx : size P (centered ρ hρ hd x) ≤ C := hC ⟨_,⟨x,rfl⟩,rfl⟩
  refine (trace_product hp ρ hρ hd c hc A hA x g).trans ?_
  rw [mul_left_comm, mul_comm (mag _ _ _ _ _)]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hx (size_nonneg _ _)).trans (le_max_right _ _))
    (hb m _ hm) (mag_pos _ _ _ _ _) (zero_le_one.trans (le_max_left _ _))

end Langlands.Shimura.ClozelPadicPlace.Lattice
