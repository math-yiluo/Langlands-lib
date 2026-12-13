import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Position
import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Blocks

/-!
# Ordered lattice classes and overlap of fixed-vector spaces
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open Matrix GeneralLinear GeneralLinear.Iwasawa ValuativeRel HarishChandraSchwartz

variable {F : Type} [Field F] [ValuativeRel F] {π : Fˣ} (hp : IsUniformizingElement (valuation F) π)
  {n : ℕ}

section
omit [ValuativeRel F]
def shift (π : Fˣ) (n : ℕ) (s : ℤ) := torus π (fun _ : Fin n => s)

lemma shift_add (a b : ℤ) : shift π n (a+b) = shift π n a * shift π n b :=
  tadd (fun _ => a) (fun _ => b)

lemma shift_zero : shift π n 0 = 1 := tzero

lemma shift_comm (x : GeneralLinear n F) (s : ℤ) : shift π n s * x = x * shift π n s := by
  apply Units.ext
  ext i j
  simp only [shift, Units.val_mul, torus_val, diagonal_mul, mul_diagonal, mul_comm]
end

lemma coord_shift (x : GeneralLinear n F) (s : ℤ) :
    coord hp (x * shift π n s) = fun i => coord hp x i + s := by
  obtain ⟨k,hk,l,hl,he⟩ := coord_spec hp x
  refine coord_eq hp (fun i j h => add_le_add_left (coord_anti hp x h) _) hk hl ?_
  change _ = k * torus π (coord hp x + fun _ => s) * l
  conv_lhs => rw [he, mul_assoc, ← shift_comm]
  rw [tadd]
  simp only [shift, mul_assoc]

lemma height_shift (x : GeneralLinear n F) (s : ℤ) : height hp (x*shift π n s) = height hp x := by
  simp only [height, coord_shift, energy, add_sub_add_right_eq_sub]

/-- The determinant valuation. -/
def degree (x : GeneralLinear n F) := ∑ i, coord hp x i

lemma degree_shift (x : GeneralLinear n F) (s : ℤ) :
    degree hp (x * shift π n s) = degree hp x + n * s := by
  simp [degree, coord_shift, Finset.sum_add_distrib]

open scoped QuotientGroup

def normalized (x : GeneralLinear n F) := x * shift π n (-(degree hp x / (n : ℤ)))

def coset (x : GeneralLinear n F) : GeneralLinear n F ⧸ integral F n :=
  QuotientGroup.mk (normalized hp x)

def Vertex (n : ℕ) := Set.range (coset hp (n := n))

def vertex (x : GeneralLinear n F) : Vertex hp n := ⟨coset hp x, x, rfl⟩

variable {hp}

def rep (x : Vertex hp n) : GeneralLinear n F := x.val.out

lemma rep_vertex (x : GeneralLinear n F) : ∃ k ∈ integral F n,
    rep (vertex hp x) = normalized hp x * k := by
  have he : (QuotientGroup.mk (normalized hp x) : GeneralLinear n F ⧸ integral F n) =
      QuotientGroup.mk (rep (vertex hp x)) := (Quotient.out_eq (vertex hp x).val).symm
  exact ⟨_,QuotientGroup.eq.mp he,(mul_inv_cancel_left _ _).symm⟩

variable (hp)
lemma vertex_right (x : GeneralLinear n F) {k : GeneralLinear n F} (hk : k ∈ integral F n) :
    vertex hp (x*k) = vertex hp x := by
  apply Subtype.ext
  change coset hp (x*k) = coset hp x
  rw [coset, coset, normalized, normalized, degree, degree, coord_right hp x hk,
    mul_assoc, ← shift_comm, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ hk]

lemma vertex_shift (x : GeneralLinear n F) (s : ℤ) : vertex hp (x*shift π n s) = vertex hp x := by
  by_cases hn : n = 0
  · subst n
    rw [eq_one_of_rank_zero F (shift π 0 s), mul_one]
  apply Subtype.ext
  change coset hp _ = coset hp _
  unfold coset normalized
  rw [degree_shift, Int.add_mul_ediv_left _ _ (by omega), mul_assoc, ← shift_add,
    show s + -(degree hp x / (n : ℤ) + s) = -(degree hp x / (n : ℤ)) by omega]

lemma vertex_surjective : Function.Surjective (vertex hp (n := n)) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

variable {hp}
lemma vertex_rep (x : Vertex hp n) : vertex hp (rep x) = x := by
  obtain ⟨x,rfl⟩ := vertex_surjective hp x
  obtain ⟨k,hk,he⟩ := rep_vertex (hp := hp) x
  rw [he, vertex_right hp _ hk, normalized, vertex_shift]

lemma rep_degree (x : Vertex hp n) [NeZero n] :
    0 ≤ degree hp (rep x) ∧ degree hp (rep x) < n := by
  obtain ⟨x,rfl⟩ := vertex_surjective hp x
  obtain ⟨k,hk,he⟩ := rep_vertex (hp := hp) x
  have hd : degree hp (rep (vertex hp x)) = degree hp x % n := by
    rw [he, degree, coord_right hp _ hk]
    change degree hp (normalized hp x) = _
    rw [normalized, degree_shift, mul_neg]
    have := Int.emod_add_mul_ediv (degree hp x) n
    omega
  rw [hd]
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩

def cost (x : Vertex hp n) : ℤ := height hp (rep x)

variable (hp)
lemma cost_vertex (x : GeneralLinear n F) : cost (vertex hp x) = height hp x := by
  obtain ⟨k,hk,he⟩ := rep_vertex (hp := hp) x
  rw [cost, he, height, coord_right hp _ hk]
  exact height_shift hp _ _

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

def groupAt (r : ℕ+) (x : GeneralLinear n F) := (principal hp n r).conj x

lemma groupAt_right (r : ℕ+) (x : GeneralLinear n F) {k : GeneralLinear n F}
    (hk : k ∈ integral F n) : groupAt hp r (x*k) = groupAt hp r x := by
  rw [groupAt, groupAt, ← CompactOpenSubgroup.conj_mul, principal_integral_conj hp r hk]

lemma groupAt_shift (r : ℕ+) (x : GeneralLinear n F) (s : ℤ) :
    groupAt hp r (x * shift π n s) = groupAt hp r x := by
  have he : (principal hp n r).conj (shift π n s) = principal hp n r := by
    apply Subtype.ext
    ext y
    rw [CompactOpenSubgroup.mem_conj, mul_assoc, ← shift_comm, inv_mul_cancel_left]
  rw [groupAt, groupAt, ← CompactOpenSubgroup.conj_mul, he]

lemma groupAt_vertex (r : ℕ+) (x : GeneralLinear n F) :
    groupAt hp r (rep (vertex hp x)) = groupAt hp r x := by
  obtain ⟨k,hk,he⟩ := rep_vertex (hp := hp) x
  rw [he, groupAt_right hp _ _ hk, normalized, groupAt_shift]

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open Matrix GeneralLinear GeneralLinear.Iwasawa ValuativeRel HarishChandraSchwartz

variable {F : Type} [Field F] [ValuativeRel F] {π : Fˣ} {hp : IsUniformizingElement (valuation F) π}
  {n : ℕ}

lemma cost_nonneg (x : Vertex hp n) : 0 ≤ cost x := by
  unfold cost height energy
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

def before (x y : Vertex hp n) :=
  Prod.Lex (· < ·) WellOrderingRel ((cost x).toNat,x) ((cost y).toNat,y)

theorem before_wf : WellFounded (before (hp := hp) (n := n)) :=
  (Nat.lt_wfRel.wf.prod_lex WellOrderingRel.isWellOrder.wf).onFun
    (f := fun x : Vertex hp n => ((cost x).toNat,x))

lemma before_of_lt {x y : Vertex hp n} (h : cost x < cost y) : before x y := by
  have := cost_nonneg x
  exact Prod.Lex.left _ _ (by omega)

lemma before_le {x y : Vertex hp n} (h : before x y) : cost x ≤ cost y := by
  have := cost_nonneg y
  have hn : (cost x).toNat ≤ (cost y).toNat := by
    have gen (a b : ℕ × Vertex hp n) (h : Prod.Lex (· < ·) WellOrderingRel a b) : a.1 ≤ b.1 := by
      cases h with
      | left _ _ h => exact h.le
      | right => exact le_rfl
    exact gen _ _ h
  omega

lemma before_total {x y : Vertex hp n} (h : x ≠ y) : before x y ∨ before y x := by
  rcases lt_trichotomy (cost x) (cost y) with l | e | l
  · exact Or.inl (before_of_lt l)
  · unfold before
    rw [e]
    rcases trichotomous_of WellOrderingRel x y with lt | eq | gt
    · exact Or.inl (Prod.Lex.right _ lt)
    · exact (h eq).elim
    · exact Or.inr (Prod.Lex.right _ gt)
  exact Or.inr (before_of_lt l)

def Neighbor (x z : Vertex hp n) : Prop := ∃ k ∈ integral F n, ∃ a : Fin n → ℤ,
    (∀ i, a i = 0 ∨ a i = 1) ∧ vertex hp (rep x * k * torus π a) = z

lemma neighbor_self (x : Vertex hp n) : Neighbor x x := by
  refine ⟨1,one_mem _,0,fun _ => Or.inl rfl,?_⟩
  rw [tzero,mul_one,mul_one,vertex_rep]

lemma neighbor_diff {x y : Vertex hp n} {k l : GeneralLinear n F} {b : Fin n → ℤ}
    (hk : k ∈ integral F n) (hl : l ∈ integral F n) (he : rep y = rep x * k * torus π b * l)
    (hb : ∀ i j, b i ≤ b j + 1) : Neighbor x y := by
  have hh : ∃ s : ℤ, ∀ i, b i - s = 0 ∨ b i - s = 1 := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => exact ⟨0,fun i => (h.false i).elim⟩
    | inr h =>
      obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ b Finset.univ_nonempty
      refine ⟨b j, fun i => ?_⟩
      have := hj i (Finset.mem_univ _)
      have := hb i j
      omega
  obtain ⟨s,hs⟩ := hh
  refine ⟨k,hk,fun i => b i - s,hs,?_⟩
  have he' : b = (fun i => b i - s) + fun _ => s := by ext; simp
  have hh := vertex_rep y
  rw [he, vertex_right hp _ hl, he', tadd, ← mul_assoc, ← shift, vertex_shift] at hh
  exact hh

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

lemma finite_vertex_image {C : Set (GeneralLinear n F)} (hC : IsCompact C) :
    (vertex hp '' C).Finite := by
  let : DiscreteTopology (GeneralLinear n F ⧸ integral F n) :=
    QuotientGroup.discreteTopology (by rw [integral_level_zero]; exact isOpen_rankPrincipalLevel _ _ _)
  let q : GeneralLinear n F → GeneralLinear n F ⧸ integral F n := QuotientGroup.mk
  have hq : (q '' C).Finite := (hC.image QuotientGroup.continuous_mk).finite_of_discrete
  apply (hq.image (fun z => vertex hp z.out)).subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨q x,⟨x,hx,rfl⟩,?_⟩
  have hk : x⁻¹ * (q x).out ∈ integral F n := QuotientGroup.eq.mp (Quotient.out_eq (q x)).symm
  simpa only [mul_inv_cancel_left] using vertex_right hp x hk

lemma finite_neighbors (x : Vertex hp n) : {z | Neighbor x z}.Finite := by
  let S : Set (Fin n → ℤ) := Set.pi Set.univ (fun _ => {0,1})
  have hs : S.Finite := Set.Finite.pi fun _ => (Set.finite_singleton _).insert _
  let C := (fun k : GeneralLinear n F => rep x * k) '' (integral F n : Set (GeneralLinear n F))
  have hc : IsCompact C := (isCompact_integralRange F n).image (continuous_const.mul continuous_id)
  apply (hs.biUnion (fun a _ => finite_vertex_image (hp := hp)
    (hc.image (continuous_id.mul (continuous_const (y := torus π a)))))).subset
  rintro z ⟨k,hk,a,ha,rfl⟩
  exact Set.mem_biUnion (show a ∈ S from fun i _ => ha i)
    ⟨_,⟨_,⟨k,hk,rfl⟩,rfl⟩,rfl⟩

def earlier (x : Vertex hp n) :=
  ((finite_neighbors x).inter_of_left {z | before z x}).toFinset.toList

lemma mem_earlier {x z : Vertex hp n} : z ∈ earlier x ↔ Neighbor x z ∧ before z x := by
  simp [earlier]

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel HarishChandraSchwartz

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : Fˣ} {hp : IsUniformizingElement (valuation F) π} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n F) V)
  (hρ : IsAdmissible ρ)

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def Between (U Z W : CompactOpenSubgroup G) : Prop :=
  ∀ z ∈ Z.1, ∃ u ∈ U.1, ∃ w ∈ W.1, z = u * w

omit [IsTopologicalGroup G] in
theorem Between.symm {U Z W : CompactOpenSubgroup G} (h : Between U Z W) : Between W Z U := by
  intro z hz
  obtain ⟨u,hu,w,hw,he⟩ := h _ (Z.1.inv_mem hz)
  exact ⟨w⁻¹,W.1.inv_mem hw,u⁻¹,U.1.inv_mem hu,by rw [← mul_inv_rev, ← he, inv_inv]⟩

theorem Between.conj {U Z W : CompactOpenSubgroup G} (h : Between U Z W) (x : G) :
    Between (U.conj x) (Z.conj x) (W.conj x) := by
  intro z hz
  rw [CompactOpenSubgroup.mem_conj] at hz
  obtain ⟨u,hu,w,hw,he⟩ := h _ hz
  refine ⟨x*u*x⁻¹,?_,x*w*x⁻¹,?_,?_⟩
  · rwa [CompactOpenSubgroup.mem_conj, show x⁻¹ * (x*u*x⁻¹) * x = u by group]
  · rwa [CompactOpenSubgroup.mem_conj, show x⁻¹ * (x*w*x⁻¹) * x = w by group]
  rw [show x*u*x⁻¹*(x*w*x⁻¹) = x*(u*w)*x⁻¹ by group, ← he]
  group

lemma conj_le {U W : CompactOpenSubgroup G} (h : U.1 ≤ W.1) (x : G) :
    (U.conj x).1 ≤ (W.conj x).1 := by
  intro z hz
  rw [CompactOpenSubgroup.mem_conj] at hz ⊢
  exact h hz
end

variable (hp)
theorem step_between {r s : ℕ+} (hr : 2 ≤ (r : ℤ))
    (x : GeneralLinear n F) (a b : Fin n → ℤ) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hab : ∀ i j, a i < a j → (s : ℤ) + b i - b j ≤ (r : ℤ)-1) :
    Between (groupAt hp r x) (groupAt hp r (x*torus π a)) (groupAt hp s (x*torus π b)) := by
  unfold groupAt
  rw [← CompactOpenSubgroup.conj_mul, ← CompactOpenSubgroup.conj_mul]
  apply Between.conj
  intro z hz
  rw [CompactOpenSubgroup.mem_conj, mem_principal] at hz
  obtain ⟨u,w,hu,hw,he⟩ := threshold_factorization hp.1 hr a b ha hab hz
  refine ⟨u,(mem_principal hp r).mpr hu,w,?_,he⟩
  rwa [CompactOpenSubgroup.mem_conj, mem_principal]

variable {hp}
lemma neighbor_levels {x z : Vertex hp n} (hz : Neighbor x z) {r s t : ℕ+}
    (hr : (r : ℤ) + 1 ≤ s) (ht : (s : ℤ) + 1 ≤ t) :
    (groupAt hp t (rep x)).1 ≤ (groupAt hp s (rep z)).1 ∧
      (groupAt hp s (rep z)).1 ≤ (groupAt hp r (rep x)).1 := by
  obtain ⟨k,hk,a,ha,rfl⟩ := hz
  rw [groupAt_vertex, ← groupAt_right hp t _ hk, ← groupAt_right hp r _ hk]
  have he := principal_neighbor hp hr ht a (fun i j => by have := ha i; have := ha j; omega)
  unfold groupAt
  rw [← CompactOpenSubgroup.conj_mul (principal hp n s)]
  exact ⟨conj_le he.1 _,conj_le he.2 _⟩

lemma neighbor_comm {x z w : Vertex hp n} (hz : Neighbor x z) (hw : Neighbor x w)
    {d : ℕ+} (hd : 3 ≤ (d : ℤ)) :
    Commute (avg ρ hρ (groupAt hp d (rep z))) (avg ρ hρ (groupAt hp d (rep w))) := by
  let r : ℕ+ := ⟨d.val-1, by omega⟩
  let t : ℕ+ := ⟨d.val+1, by omega⟩
  have hr : (r : ℤ) + 1 ≤ d := by unfold r; simp
  have ht : (d : ℤ) + 1 ≤ t := by unfold t; simp
  have hrt : (t : ℤ) ≤ 2 * r := by unfold t r; simp; omega
  have he := neighbor_levels hw hr ht
  apply avg_comm
  intro g hg
  have h := (neighbor_levels hz hr ht).2 hg
  rw [groupAt, CompactOpenSubgroup.mem_conj] at h
  have hlo := conj_le he.1 (rep x)⁻¹
  have hhi := conj_le he.2 (rep x)⁻¹
  unfold groupAt at hlo hhi
  rw [CompactOpenSubgroup.conj_mul, inv_mul_cancel, CompactOpenSubgroup.conj_one] at hlo
  rw [CompactOpenSubgroup.conj_mul (principal hp n r), inv_mul_cancel,
    CompactOpenSubgroup.conj_one] at hhi
  have hn := congrArg (CompactOpenSubgroup.conj (rep x)) (principal_normalize hp hrt hlo hhi h)
  simp only [CompactOpenSubgroup.conj_mul, mul_assoc, mul_inv_cancel_left] at hn
  rw [groupAt, CompactOpenSubgroup.conj_mul]
  exact hn

variable {d : ℕ+} (hd : 3 ≤ (d : ℤ))

include hd in
theorem displacement {x : Vertex hp n} (y : GeneralLinear n F)
    (hn : ∀ z ∈ earlier x, ¬ Between (groupAt hp d (rep x)) (groupAt hp d (rep z)) (groupAt hp d y))
    (i j : Fin n) :
    let b := coord hp (y⁻¹ * rep x)
    (b i - b j)^2 - |b i - b j| ≤ height hp y - cost x := by
  let b := -coord hp (y⁻¹ * rep x)
  obtain ⟨a,k,l,hk,hl,hy,hx,hb,hs⟩ := relative_position hp (rep x) y
  have hstep (s : ℤ) : energy a ≤ energy (a + step b s) := by
    by_contra! h
    let z := vertex hp (rep x * k * torus π (step b s))
    have he : z ∈ earlier x := by
      refine mem_earlier.mpr ⟨⟨k,hk,step b s,step_bit b s,rfl⟩,before_of_lt ?_⟩
      rw [cost_vertex, hs, cost, hx]
      exact h
    apply hn z he
    rw [groupAt_vertex, hy, groupAt_right hp _ _ hl, ← groupAt_right hp d (rep x) hk]
    apply step_between hp (by omega) _ _ _ (step_bit b s)
    intro u v huv
    simp only [step,b] at huv
    split_ifs at huv <;> omega
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨L,_,hL⟩ := Finset.exists_min_image _ b Finset.univ_nonempty
  obtain ⟨H,_,hH⟩ := Finset.exists_max_image _ b Finset.univ_nonempty
  have he := energy_gap_bound (a := a) (b := b) (fun u => hL u (Finset.mem_univ _))
    (fun u => hH u (Finset.mem_univ _)) (fun s _ => hstep s) j i
  have he' : b j - b i = coord hp (y⁻¹*rep x) i - coord hp (y⁻¹*rep x) j := by
    simp only [b, Pi.neg_apply]; ring
  rw [he'] at he
  exact he.trans (sub_le_sub hb hx.le)

include hd in
theorem overlap {x y : Vertex hp n} (h : before y x) :
    ∃ z ∈ earlier x, Between (groupAt hp d (rep x)) (groupAt hp d (rep z)) (groupAt hp d (rep y)) := by
  by_contra! hn
  have he := displacement hd (rep y) hn
  have hle := before_le h
  obtain ⟨a,k,l,hk,hl,hy,_⟩ := relative_position hp (rep x) (rep y)
  have hne : Neighbor x y := by
    apply neighbor_diff hk hl hy
    intro i j
    simp only [Pi.neg_apply]
    specialize he j i
    change _ ≤ cost y - cost x at he
    by_contra! hh
    rw [abs_of_pos (by omega)] at he
    have ht : 2 ≤ coord hp ((rep y)⁻¹ * rep x) j - coord hp ((rep y)⁻¹ * rep x) i := by omega
    nlinarith
  apply hn y (mem_earlier.mpr ⟨hne,h⟩)
  exact fun z hz => ⟨1,one_mem _,z,hz,(one_mul _).symm⟩

variable (hp)
def splitAt (hd : 3 ≤ (d : ℤ)) : Splitting (Vertex hp n) (Module.End ℂ V) where
  e x := avg ρ hρ (groupAt hp d (rep x))
  idempotent _ := avg_idem ρ hρ _
  before := before
  wf := before_wf
  total := before_total
  earlier := earlier
  lt h := (mem_earlier.mp h).2
  comm h := neighbor_comm ρ hρ (neighbor_self _) (mem_earlier.mp h).1 hd
  pair h h' := neighbor_comm ρ hρ (mem_earlier.mp h).1 (mem_earlier.mp h').1 hd
  overlap h := by
    obtain ⟨z,hz,he⟩ := overlap hd h
    exact ⟨z,hz,avg_between ρ hρ _ _ _ he,avg_between ρ hρ _ _ _ he.symm⟩

include hd in
theorem block_displacement {x : Vertex hp n} (y : GeneralLinear n F)
    (hn : (splitAt hp ρ hρ hd).block x * avg ρ hρ (groupAt hp d y) ≠ 0) (i j : Fin n) :
    let b := coord hp (y⁻¹ * rep x)
    (b i - b j)^2 - |b i - b j| ≤ height hp y - cost x := by
  apply displacement hd y _ i j
  intro z hz h
  exact hn ((splitAt hp ρ hρ hd).right_cut (x := x) (z := z) hz (avg_between ρ hρ _ _ _ h))

end Langlands.Shimura.ClozelPadicPlace.Lattice
