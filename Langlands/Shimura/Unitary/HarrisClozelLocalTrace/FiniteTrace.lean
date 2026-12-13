import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Vertices
import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Blocks
import Langlands.Representation.Hecke.IntegratedConvolution

/-!
# Truncation of the twisted trace by the level of a test
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel HarishChandraSchwartz Finset

variable {n : ℕ}

lemma energy_drop {a c : Fin n → ℤ} (hc : ∀ i, c i = 0 ∨ c i = 1)
    (ha : ∀ i j, c i < c j → a j < a i) {i j : Fin n} (h : c i < c j) :
    energy (a+c) < energy a := by
  have he {u v} (hu : c u < c v) : ((a+c) u - (a+c) v)^2 < (a u - a v)^2 := by
    have := ha u v hu
    rw [Pi.add_apply, Pi.add_apply, show c u = 0 by have := hc u; have := hc v; omega,
      show c v = 1 by have := hc u; have := hc v; omega]
    nlinarith
  have hl (u v) : ((a+c) u - (a+c) v)^2 ≤ (a u - a v)^2 := by
    rcases lt_trichotomy (c u) (c v) with lt | eq | gt
    · exact (he lt).le
    · simp [eq]
    rw [sub_sq_comm, sub_sq_comm (a u)]
    exact (he gt).le
  exact sum_lt_sum (fun u _ => sum_le_sum (fun v _ => hl u v))
    ⟨i,mem_univ _,sum_lt_sum (fun v _ => hl i v) ⟨j,mem_univ _,he h⟩⟩

lemma exists_drop {a : Fin n → ℤ} (ha : Antitone a) {r : ℤ} (hr : 0 ≤ r)
    {i j : Fin n} (h : (n : ℤ) * r < a i - a j) :
    ∃ c : Fin n → ℤ, (∀ u, c u = 0 ∨ c u = 1) ∧
      (∀ u v, c u < c v → r < a u - a v) ∧ energy (a+c) < energy a := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have he : ¬ Monotone (fun u => a u + (u.val : ℤ)*r) := by
      intro hm
      rcases le_total i j with hij | hij
      · have ht := hm hij
        dsimp only at ht
        have hl : (j.val : ℤ)*r ≤ ((n+1 : ℕ) : ℤ)*r :=
          mul_le_mul_of_nonneg_right (by omega) hr
        have h0 : 0 ≤ (i.val : ℤ)*r := by positivity
        omega
      have := ha hij
      have : 0 ≤ ((n+1 : ℕ) : ℤ)*r := by positivity
      omega
    rw [Fin.monotone_iff_le_succ] at he
    push Not at he
    obtain ⟨k,hk⟩ := he
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hk
    let c := fun u : Fin (n+1) => if u ≤ k.castSucc then (0 : ℤ) else 1
    have hc (u) : c u = 0 ∨ c u = 1 := by unfold c; split <;> simp
    have hgap (u v) (hu : c u < c v) : r < a u - a v := by
      have h1 : u ≤ k.castSucc := by unfold c at hu; split_ifs at hu <;> omega
      have h2 : k.succ ≤ v := by
        have ht : k.castSucc < v := by unfold c at hu; split_ifs at hu <;> omega
        simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at ht ⊢
        omega
      have := ha h1
      have := ha h2
      omega
    refine ⟨c,hc,hgap,energy_drop hc (fun u v huv => by have := hgap u v huv; omega)
      (i := k.castSucc) (j := k.succ) ?_⟩
    simp [c]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : Fˣ} (hp : IsUniformizingElement (valuation F) π)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n F) V)
  (hρ : IsAdmissible ρ) {d : ℕ+} (hd : 3 ≤ (d : ℤ))

include hd in
theorem block_cutoff (x : Vertex hp n) (r : ℕ+) (i j : Fin n)
    (h : (n : ℤ)*r < coord hp (rep x) i - coord hp (rep x) j) :
    (splitAt hp ρ hρ hd).block x * avg ρ hρ (principal hp n r) = 0 := by
  let a := coord hp (rep x)
  obtain ⟨c,hc,hgap,hlt⟩ := exists_drop (coord_anti hp (rep x)) (by omega : 0 ≤ (r : ℤ)) h
  obtain ⟨k,hk,l,hl,he⟩ := coord_spec hp (rep x)
  change rep x = k * torus π a * l at he
  let z := vertex hp (rep x*l⁻¹*torus π c)
  have he' : rep x*l⁻¹ = k*torus π a := by rw [he,mul_inv_cancel_right]
  have hz : z ∈ earlier x := by
    refine mem_earlier.mpr ⟨⟨l⁻¹,inv_mem hl,c,hc,rfl⟩,before_of_lt ?_⟩
    rw [cost_vertex, he',mul_assoc, ← tadd, height, coord_left hp _ hk]
    change height hp (torus π (a+c)) < energy a
    rw [height_torus]
    exact hlt
  apply (splitAt hp ρ hρ hd).right_cut (x := x) (z := z) hz
  change avg ρ hρ (groupAt hp d (rep x)) * avg ρ hρ (groupAt hp d (rep z)) * _ = _
  apply avg_between
  have ht := step_between hp (s := r) (r := d) (by omega) (rep x*l⁻¹) c (-a) hc
    (fun u v huv => by
      have := hgap u v huv
      simp only [Pi.neg_apply,a]
      omega)
  have hg : groupAt hp r k = principal hp n r := principal_integral_conj hp r hk
  rw [groupAt_right hp d _ (inv_mem hl),he', tneg, mul_inv_cancel_right,
    hg] at ht
  rw [show groupAt hp d (rep z) = _ from groupAt_vertex hp d _,he']
  exact ht

def box (n : ℕ) (R : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Icc (-(R : ℤ)) (R : ℤ))

lemma mem_box {R : ℕ} {a : Fin n → ℤ} : a ∈ box n R ↔ ∀ i, |a i| ≤ R := by
  simp only [box,Fintype.mem_piFinset,mem_Icc,abs_le]

lemma card_box (n R : ℕ) : (box n R).card = (2 * R + 1)^n := by
  simp [box, Int.card_Icc, show ((R : ℤ) + 1 + R).toNat = 2*R+1 by omega]

lemma finite_type (a : Fin n → ℤ) : {x : Vertex hp n | coord hp (rep x) = a}.Finite := by
  have hc := (isCompact_integralRange F n).image (continuous_id.mul (continuous_const (y := torus π a)))
  apply (finite_vertex_image (hp := hp) hc).subset
  intro x hx
  obtain ⟨k,hk,l,hl,he⟩ := coord_spec hp (rep x)
  change coord hp (rep x) = a at hx
  rw [hx] at he
  refine ⟨k*torus π a,⟨k,hk,rfl⟩,?_⟩
  have he' := vertex_rep x
  rwa [he,vertex_right hp _ hl] at he'

def ofType (a : Fin n → ℤ) := (finite_type hp a).toFinset

lemma mem_type {a : Fin n → ℤ} {x : Vertex hp n} : x ∈ ofType hp a ↔ coord hp (rep x) = a := by
  simp [ofType]

def ball (n R : ℕ) : Finset (Vertex hp n) := by
  classical
  exact (box n R).biUnion (ofType hp)

lemma mem_ball {R : ℕ} {x : Vertex hp n} : x ∈ ball hp n R ↔ ∀ i, |coord hp (rep x) i| ≤ R := by
  simp only [ball,mem_biUnion,mem_type,mem_box]
  exact ⟨by rintro ⟨_,h,rfl⟩; exact h,fun h => ⟨_,h,rfl⟩⟩

lemma bound_by_spread {a : Fin n → ℤ} {r : ℤ}
    (hdeg : 0 ≤ ∑ i, a i ∧ ∑ i, a i < (n : ℤ)) (h : ∀ i j, a i - a j ≤ r) (i : Fin n) :
    |a i| ≤ r := by
  rw [abs_le]
  constructor
  · by_contra! hlt
    have ht : ∑ j, a j < ∑ _ : Fin n, (0 : ℤ) :=
      sum_lt_sum_of_nonempty ⟨i,mem_univ _⟩ fun j _ => by have := h j i; omega
    simp only [sum_const_zero] at ht
    omega
  · by_contra! hlt
    have ht : ∑ _ : Fin n, (1 : ℤ) ≤ ∑ j, a j :=
      sum_le_sum fun j _ => by have := h i j; omega
    simp at ht
    omega

include hd in
theorem block_outside (r : ℕ+) (x : Vertex hp n) (hx : x ∉ ball hp n (n*r.val)) :
    (splitAt hp ρ hρ hd).block x * avg ρ hρ (principal hp n r) = 0 := by
  by_contra hn
  apply hx
  rw [mem_ball]
  intro i
  have : NeZero n := ⟨by have := i.isLt; omega⟩
  apply bound_by_spread (rep_degree x) _ i
  intro u v
  rw [Nat.cast_mul]
  exact le_of_not_gt (fun h => hn (block_cutoff hp ρ hρ hd x r u v h))

open MeasureTheory HarmonicAnalysis JacquetLanglands BaseChange

variable [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [TotallyDisconnectedSpace (GeneralLinear n F)] [MeasurableSpace (GeneralLinear n F)]
  [BorelSpace (GeneralLinear n F)]

def proj (hd : 3 ≤ (d : ℤ)) (x : Vertex hp n) : finiteRankEnd V :=
  ⟨(splitAt hp ρ hρ hd).block x, (avg_finite ρ hρ (groupAt hp d (rep x))).comp_right
    ((splitAt hp ρ hρ hd).remove (earlier x))⟩

set_option maxHeartbeats 600000 in
include hd in
theorem finite_trace (hi : ρ.IsIrreducible) (hu : avg ρ hρ (principal hp n d) ≠ 0)
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (A : Module.End ℂ V)
    (r : ℕ+) (f : SchwartzBruhat (GeneralLinear n F))
    (hf : ∀ g ∈ (principal hp n r).1, ∀ t, f (g*t) = f t) :
    twistedDistribution μ ρ hρ A f = ∑ x ∈ ball hp n (n*r.val), ∫ g, f g *
      blockTrace (proj hp ρ hρ hd x) (ρ g ∘ₗ A) ∂μ := by
  refine (splitAt hp ρ hρ hd).trace_formula (fun _ => avg_finite ρ hρ _) ?_ μ ρ hρ A f _ ?_
  · intro a ha
    ext v
    apply avg_separates ρ hρ hi _ hu
    intro g
    have he := ha (vertex hp g)
    change avg ρ hρ (groupAt hp d (rep (vertex hp g))) * a = 0 at he
    rw [groupAt_vertex] at he
    exact DFunLike.congr_fun he v
  · intro x hx
    have he : avg ρ hρ (principal hp n r) * Hecke.integratedAction μ ρ hρ.1 f =
        Hecke.integratedAction μ ρ hρ.1 f := by
      ext v
      apply Compact.averageMap_id ρ hρ.1 (principal hp n r).1 (principal hp n r).2 (Hecke.integratedAction μ ρ hρ.1 f v)
      intro g
      have hg : Hecke.TestFunction.leftTranslate g.val f = f := by
        ext t
        exact hf _ ((principal hp n r).1.inv_mem g.property) t
      change ρ g.val (Hecke.integratedAction μ ρ hρ.1 f v) = _
      rw [← Hecke.integratedAction_leftTranslate μ ρ hρ.1, hg]
    change _ * (Hecke.integratedAction μ ρ hρ.1 f * A) = 0
    rw [← he, ← mul_assoc, ← mul_assoc, block_outside hp ρ hρ hd r x hx, zero_mul, zero_mul]

end Langlands.Shimura.ClozelPadicPlace.Lattice
