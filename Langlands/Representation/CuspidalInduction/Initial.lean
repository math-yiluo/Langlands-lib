import Langlands.Representation.CuspidalInduction.Averages
import Langlands.Representation.CuspidalInduction.FullType

/-! The initial system on a set of cells. The geometric inputs are group
incidences and a three-factor decomposition along each nondegenerate segment. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Type v} {V : Type w} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V}

/-- The three factors have distinct roles. The first and last lie in the
two endpoint groups and the middle one can be used at either end. -/
structure Along (A B C : Subgroup G) : Prop where
  factor : ∀ g ∈ B, ∃ u ∈ C, ∃ m ∈ A ⊓ C, ∃ n ∈ A, u*m*n = g

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem along_of_direction {A B C U M N : Subgroup G}
    (positive : B ⊓ U ≤ C ⊓ U)
    (stationary : B ⊓ M ≤ A ⊓ M ∧ B ⊓ M ≤ C ⊓ M)
    (negative : B ⊓ N ≤ A ⊓ N)
    (split : ∀ g ∈ B, ∃ u ∈ B ⊓ U, ∃ m ∈ B ⊓ M, ∃ n ∈ B ⊓ N, u*m*n = g) :
    Along A B C := by
  constructor
  intro g hg
  obtain ⟨u,hu,m,hm,n,hn,e⟩ := split g hg
  exact ⟨u,(positive hu).1,m,⟨(stationary.1 hm).1,(stationary.2 hm).1⟩,n,(negative hn).1,e⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem Along.product {A B C : Subgroup G} (h : Along A B C) :
    ∀ g ∈ B, ∃ z ∈ C, ∃ x ∈ A, z * x = g := by
  intro g hg
  obtain ⟨u,hu,m,hm,n,hn,e⟩ := h.factor g hg
  exact ⟨u*m,C.mul_mem hu hm.2,n,hn,e⟩

/- Move the face inclusion from nearby points to the full open cell. -/
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem face_le [TopologicalSpace X] (K : X → Subgroup G) {x y : X} {cell : Set X}
    (near : ∀ᶠ q in 𝓝 x, K x ≤ K q)
    (incidence : x ∈ closure cell) (constant : ∀ q ∈ cell, K q = K y) :
    K x ≤ K y := by
  obtain ⟨q,hq,le⟩ := (mem_closure_iff_frequently.mp incidence).and_eventually near |>.exists
  exact (constant q hq) ▸ le

/-- The two face relations and the segment identity of Definition 3.4. -/
structure Consistent (face : X → X → Prop) (seg : X → X → Set X)
    (P : X → Module.End κ V) : Prop where
  idem : ∀ x v, P x (P x v) = P x v
  nest : ∀ x y, face x y → ∀ v, P x (P y v) = P y v ∧ P y (P x v) = P y v
  convex : ∀ x z, ∀ y ∈ seg x z, ∀ v, P z (P y (P x v)) = P z (P x v)

variable (A : X → CompactOpenData κ G) (hπ : IsSmooth π)

theorem consistent_averages {face : X → X → Prop} {seg : X → X → Set X}
    (nested : ∀ x y, face x y → (A x).H ≤ (A y).H)
    (singleton : ∀ x y, y ∈ seg x x → y = x)
    (along : ∀ x z, x ≠ z → ∀ y ∈ seg x z, Along (A x).H (A y).H (A z).H) :
    Consistent face seg (fun x => (A x).avg hπ) := by
  refine ⟨fun x => (A x).avg_idempotent hπ,fun x y h =>
    (A x).nested (A y) hπ (nested x y h),?_⟩
  intro x z y hy v
  by_cases e : x = z
  · subst z
    rw [singleton x y hy,(A x).avg_idempotent hπ]
  exact (A z).insert (A x) (A y) hπ (along x z e y hy).product v

theorem equivariant_averages [MulAction G X]
    (equiv : ∀ (g : G) x, (A (g • x)).H = (A x).H.map (MulAut.conj g).toMonoidHom)
    (g : G) (x : X) (v : V) :
    (A (g • x)).avg hπ (π g v) = π g ((A x).avg hπ v) :=
  (A x).conjugate (A (g • x)) hπ g (equiv g x) v

theorem initial_nonzero {K : X → ℝ≥0 → Subgroup G}
    (atDepth : ∀ x, (A x).H = K x (depth π K))
    (least : IsLeast (depths π K) (depth π K)) :
    ∃ x, (A x).avg hπ ≠ 0 := by
  obtain ⟨x,v,hv,hx⟩ := least.1
  refine ⟨x, ?_⟩
  intro hz
  have e := (A x).onFixed hπ (v := v) (by rw [atDepth]; exact hx)
  rw [hz] at e
  exact hv e.symm

theorem initial_finite (adm : ∀ U : OpenSubgroup G,
    FiniteDimensional κ (fixedVectors π U.toSubgroup)) (x : X) :
    FiniteDimensional κ (LinearMap.range ((A x).avg hπ)) := by
  rw [(A x).image hπ]
  exact adm (A x).group

theorem initial_natural {Y : Type z} [AddCommGroup Y] [Module κ Y]
    {σ : Representation κ G Y} (hσ : IsSmooth σ) (e : π.Equiv σ)
    (x : X) (v : V) :
    e.toLinearEquiv ((A x).avg hπ v) = (A x).avg hσ (e.toLinearEquiv v) :=
  (A x).intertwines hπ hσ e.toIntertwiningMap v
end CuspidalInduction
