import Langlands.Representation.CuspidalInduction.SampledWalls

/-! The complete choice of regular times on a translated ray. -/
noncomputable section
namespace CuspidalInduction.CutSpace
open Langlands.Geometry.Building.AffineRootSystem Filter Topology Set
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {Ψ : Set (P →ᵃ[ℝ] ℝ)} {x : P} {d : V}

structure Walk (Ψ : Set (P →ᵃ[ℝ] ℝ)) (x : P) (d : V) where
  a : P
  initial : a ∈ facet Ψ x
  time : ℕ → ℝ
  start : time 0 = 0
  mono : StrictMono time
  cofinal : Tendsto time atTop atTop
  full : ∀ i, affineSpan ℝ (facet Ψ (time i • d +ᵥ a)) = affineSpan ℝ (facet Ψ x)
  normal : ℕ → V
  tangent : ∀ i, normal i ∈ vectorSpan ℝ (facet Ψ x)
  step : ∀ i, facetRel Ψ (time i • d +ᵥ a) (time (i+1) • d +ᵥ a) ∨
    ∃ p, Across Ψ (time i • d +ᵥ a) (time (i+1) • d +ᵥ a) (normal i) p

theorem walk (fin : ∀ (x : P) (b : Module.Dual ℝ V → ℝ),
    {f | f ∈ Ψ ∧ |f x| ≤ b f.linear}.Finite) (hd : d ∈ vectorSpan ℝ (facet Ψ x)) :
    Nonempty (Walk Ψ x d) := by
  have count : Ψ.Countable := by
    refine (countable_iUnion fun n : ℕ => (fin x (fun _ => n)).countable).mono ?_
    intro f hf
    obtain ⟨n,hn⟩ := exists_nat_gt |f x|
    exact mem_iUnion.mpr ⟨n,hf,hn.le⟩
  have near := eventually_mem_facetClosure fin
  obtain ⟨a,ha,sep⟩ := separate (near x) count d
  have dir : d ∈ vectorSpan ℝ (facet Ψ a) := by rw [facet_eq_of_mem ha]; exact hd
  obtain ⟨t,zero,mono,cof,off,single⟩ := times (fun B => bounded_marks d B (fin a)) (initial_clear dir)
  choose n hn pts using fun i => step_normal near dir sep (mono (Nat.lt_succ_self i))
    (off i) (off (i+1)) (single i)
  refine ⟨a,ha,t,zero,mono,cof,?_,n,?_,pts⟩
  · intro i
    rw [same_plane near dir (off i),facet_eq_of_mem ha]
  intro i
  rw [← facet_eq_of_mem ha]
  exact hn i

end CuspidalInduction.CutSpace
