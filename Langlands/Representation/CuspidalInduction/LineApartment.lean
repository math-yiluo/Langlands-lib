import Langlands.Representation.CuspidalInduction.Extend
/-! Passage from finite subsegments to an apartment of the full line.
A second argument removes the backward radical of a pointwise ray fixer. -/
noncomputable section
namespace CuspidalInduction
open Filter Topology
universe u v
variable {G : Type u} [Group G] {T : Type v} [MulAction G T]

theorem whole_line [TopologicalSpace G] [TopologicalSpace T]
    {K : Subgroup G} [CompactSpace K] (p : ℝ → T) {A : Set T}
    (closed : IsClosed A) (cont : ∀ y : T, Continuous (fun g : K => g.val⁻¹ • y))
    (each : ∀ n : ℕ, ∃ g ∈ K, ∀ t : ℝ, |t| ≤ n → g⁻¹ • p t ∈ A) :
    ∃ g ∈ K, ∀ t : ℝ, g⁻¹ • p t ∈ A := by
  let C (n : ℕ) := {g : K | ∀ t : ℝ, |t| ≤ n → g.val⁻¹ • p t ∈ A}
  have cls (n : ℕ) : IsClosed (C n) := by
    have eq : C n = ⋂ t : ℝ, ⋂ _ : |t| ≤ n, (fun g : K => g.val⁻¹ • p t) ⁻¹' A := by
      ext g; simp [C]
    rw [eq]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => closed.preimage (cont (p t))
  have down (n : ℕ) : C (n+1) ⊆ C n := by
    intro g h t ht
    exact h t (ht.trans (Nat.cast_le.mpr (Nat.le_succ n)))
  have live (n : ℕ) : (C n).Nonempty := by
    obtain ⟨g,hg,ok⟩ := each n
    exact ⟨⟨g,hg⟩,ok⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C down live (cls 0).isCompact cls
  refine ⟨g.val,g.property,fun t => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  exact Set.mem_iInter.mp hg n t hn.le

def FixesPath (p : ℝ → T) (g : G) := ∀ t : ℝ, 0 ≤ t → g • p t = p t

theorem ray_factors (p : ℝ → T) {U L Q : Subgroup G} {g : G}
    (fixes : FixesPath p g)
    (dec : ∃ u ∈ U, ∃ l ∈ L, ∃ q ∈ Q, u*l*q = g)
    (pos : ∀ u ∈ U, FixesPath p u)
    (mid : ∀ l ∈ L, FixesPath p l)
    (shrink : ∀ q ∈ Q, FixesPath p q → q = 1) :
    ∃ u ∈ U, ∃ l ∈ L, u*l = g := by
  obtain ⟨u,hu,l,hl,q,hq,rfl⟩ := dec
  have eq : q = 1 := by
    apply shrink q hq
    intro t ht
    apply MulAction.injective (u*l)
    change (u*l) • (q • p t) = (u*l) • p t
    rw [← mul_smul,fixes t ht,mul_smul,mid _ hl t ht,pos _ hu t ht]
  exact ⟨u,hu,l,hl,by rw [eq,mul_one]⟩

theorem ray_conjugates {S U L : Subgroup G}
    (sub : U ≤ S) (norm : ∀ l ∈ L, MovesGroup l S S)
    {g : G} (dec : ∃ u ∈ U, ∃ l ∈ L, u*l = g) : MovesGroup g S S := by
  obtain ⟨u,hu,l,hl,rfl⟩ := dec
  have h : MovesGroup u S S := by
    intro r
    constructor
    · exact fun hr => S.mul_mem (S.mul_mem (sub hu) hr) (S.inv_mem (sub hu))
    intro hr
    simpa [mul_assoc] using S.mul_mem (S.mul_mem (S.inv_mem (sub hu)) hr) (sub hu)
  exact h.mul (norm l hl)

end CuspidalInduction
