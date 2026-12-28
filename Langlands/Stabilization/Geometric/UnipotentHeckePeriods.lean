import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Pi.Lemmas

/-! # A common right level and finite central coset decomposition -/

noncomputable section
open Set Filter
open scoped Classical Topology
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.HeckePeriods

variable {X Z : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [Group Z]

/-- Right translations preserving a function. -/
def periods (f : X → ℂ) : Subgroup X where
  carrier := {k | ∀ x, f (x * k) = f x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [← mul_assoc,hb,ha]
  inv_mem' := by
    intro a ha x
    simpa only [inv_mul_cancel_right] using (ha (x * a⁻¹)).symm

variable (c : Z →* X) (χ : Z →* ℂˣ) (f : X → ℂ)
    (he : ∀ z x, f (c z * x) = (χ z : ℂ)⁻¹ * f x)
    (C : Set X) (hc : IsCompact C) (hs : ∀ x, f x ≠ 0 → ∃ z, c z * x ∈ C)

include he hc hs in
theorem isOpen_periods (hl : IsLocallyConstant f) : IsOpen (periods f : Set X) := by
  let N := {p : X × X | f (p.1 * p.2) = f p.1}
  have hn : IsOpen N := ((hl.comp_continuous (continuous_fst.mul continuous_snd)).prodMk
    (hl.comp_continuous continuous_fst)) {p | p.1 = p.2}
  obtain ⟨U,V,_,hv,hu,h1,h⟩ := generalized_tube_lemma hc (isCompact_singleton (x := (1 : X))) hn
    (by rintro ⟨x,k⟩ ⟨_,hk⟩; change k = 1 at hk; change f (x * k) = f x; rw [hk,mul_one])
  have eq (k : X) (hk : k ∈ V) (x : X) (hx : f x ≠ 0) : f (x * k) = f x := by
    obtain ⟨z,hz⟩ := hs x hx
    have e : f (c z * x * k) = f (c z * x) := h (show (c z * x,k) ∈ U ×ˢ V from ⟨hu hz,hk⟩)
    rw [mul_assoc,he,he] at e
    exact mul_left_cancel₀ (inv_ne_zero (Units.ne_zero _)) e
  apply (periods f).isOpen_of_mem_nhds (g := 1)
  have hV := hv.mem_nhds (h1 (mem_singleton (1 : X)))
  have hi : ∀ᶠ k : X in 𝓝 1, k⁻¹ ∈ V := continuousAt_inv.preimage_mem_nhds (by simpa using hV)
  filter_upwards [hV,hi] with k hk hki
  intro x
  by_cases hx : f x = 0
  · by_cases hy : f (x * k) = 0
    · exact hy.trans hx.symm
    · simpa only [mul_inv_cancel_right] using (eq k⁻¹ hki _ hy).symm
  · exact eq k hk x hx

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]

/-- Intersect the period group on one axis with a prescribed level. -/
def axis (H : Subgroup (∀ i, G i)) (i : ι) (K : Subgroup (G i)) : Subgroup (G i) :=
  K ⊓ H.comap (show G i →* (∀ i, G i) from
    ⟨⟨Pi.mulSingle i,Pi.mulSingle_one _⟩,Pi.mulSingle_mul i⟩)

omit [Fintype ι] in
theorem axis_topology {H : Subgroup (∀ i, G i)} (hh : IsOpen (H : Set (∀ i, G i)))
    (i : ι) {K : Subgroup (G i)} (ho : IsOpen (K : Set (G i))) (hk : IsCompact (K : Set (G i))) :
    IsOpen (axis H i K : Set (G i)) ∧ IsCompact (axis H i K : Set (G i)) := by
  have he : IsOpen (axis H i K : Set (G i)) := ho.inter (hh.preimage (continuous_mulSingle i))
  let U : OpenSubgroup (G i) := ⟨axis H i K,he⟩
  exact ⟨he,hk.of_isClosed_subset U.isClosed fun _ h => h.1⟩

omit [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] in
theorem axis_product (H : Subgroup (∀ i, G i)) (K : ∀ i, Subgroup (G i))
    (x : ∀ i, G i) (hx : ∀ i, x i ∈ axis H i (K i)) : x ∈ H := by
  have step (s : Finset ι) : (fun i => if i ∈ s then x i else 1) ∈ H := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,ite_false]
      exact H.one_mem
    | @insert i s hi ih =>
      have he : (fun j => if j ∈ insert i s then x j else 1) =
          Pi.mulSingle i (x i) * (fun j => if j ∈ s then x j else 1) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [hi]
        · simp [hj]
      rw [he]
      exact H.mul_mem (hx i).2 ih
  simpa using step Finset.univ

end Product

variable (K : Subgroup X)

/-- Saturation of a right level coset by the left action of the centre. -/
def cell (x : X) : Set X := {y | ∃ z k, k ∈ K ∧ c z * y = x * k}

omit [TopologicalSpace X] [IsTopologicalGroup X] in
theorem self_mem (x : X) : x ∈ cell c K x := ⟨1,1,K.one_mem,by simp⟩

omit [TopologicalSpace X] [IsTopologicalGroup X] in
theorem cell_eq {x y : X} (h : y ∈ cell c K x) : cell c K y = cell c K x := by
  obtain ⟨z,k,hk,e⟩ := h
  ext t
  constructor
  · rintro ⟨w,l,hl,et⟩
    exact ⟨z * w,k * l,K.mul_mem hk hl,by rw [map_mul,mul_assoc,et,← mul_assoc,e,mul_assoc]⟩
  · rintro ⟨w,l,hl,et⟩
    refine ⟨z⁻¹ * w,k⁻¹ * l,K.mul_mem (K.inv_mem hk) hl,?_⟩
    have ex : x = c z * y * k⁻¹ := by rw [e,mul_inv_cancel_right]
    rw [map_mul,map_inv,mul_assoc,et,ex,← mul_assoc,← mul_assoc,inv_mul_cancel_left,mul_assoc]

theorem cell_open (ho : IsOpen (K : Set X)) (x : X) : IsOpen (cell c K x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [← cell_eq c K hy]
  have h : Continuous (fun t : X => y⁻¹ * t) := continuous_const.mul continuous_id
  filter_upwards [(ho.preimage h).mem_nhds (x := y) (by simp)] with t ht
  exact ⟨1,y⁻¹ * t,ht,by simp⟩

include hc hs in
/-- A subspace containing each individual restriction contains the whole
function. Compactness modulo the centre makes a finite sum suffice. -/
theorem mem_of_cells (ho : IsOpen (K : Set X)) (U : Submodule ℂ (X → ℂ))
    (hu : ∀ x, (cell c K x).indicator f ∈ U) : f ∈ U := by
  obtain ⟨s,hs'⟩ := hc.elim_finite_subcover (cell c K) (cell_open c K ho)
    (fun x _ => mem_iUnion.mpr ⟨x,self_mem c K x⟩)
  let t := s.image (cell c K)
  have he : f = ∑ B ∈ t, B.indicator f := by
    funext x
    rw [Finset.sum_apply]
    by_cases hx : f x = 0
    · simp [indicator,hx]
    · obtain ⟨z,hz⟩ := hs x hx
      obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs' hz)
      have hm : x ∈ cell c K y := by
        obtain ⟨w,k,hk,e⟩ := hxy
        exact ⟨w * z,k,hk,by rw [map_mul,mul_assoc,e]⟩
      rw [Finset.sum_eq_single_of_mem (cell c K y) (Finset.mem_image_of_mem _ hy),indicator_of_mem hm]
      intro B hB hn
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hB
      exact indicator_of_notMem (fun h => hn ((cell_eq c K h).symm.trans (cell_eq c K hm))) _
  rw [he]
  apply Submodule.sum_mem
  intro B hB
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hB
  exact hu x

end Langlands.Stabilization.Geometric.HeckePeriods
