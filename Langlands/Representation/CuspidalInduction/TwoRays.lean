import Langlands.Representation.CuspidalInduction.MetricJoin

/-! Finite segments of the concatenated rays, and compact extraction
in the product of two copies of the point set. -/
noncomputable section
namespace CuspidalInduction
open scoped Pointwise
universe u v
variable {T : Type v} [MetricSpace T] {line : T → T → ℝ → T}
    {x z : T} {P Q : ℝ → T}

structure EndRay (x z : T) (P : ℝ → T) : Prop where
  base : P 0 = x
  unit : x ≠ P 1
  straight : dist (P 1) z = dist (P 1) x + dist x z
  nested : ∀ a b, 0 ≤ a → a ≤ b → dist x (P b) = dist x (P a) + dist (P a) (P b)

theorem EndRay.span (hp : EndRay x z P) (hq : EndRay z x Q) (M : StraightMetric line)
    (ne : x ≠ z) {b : ℝ} (hb : 1 ≤ b) {A : Set T}
    (conv : ∀ u ∈ A, ∀ v ∈ A, ∀ w, dist u v = dist u w + dist w v → w ∈ A)
    (u : P b ∈ A) (v : Q b ∈ A) :
    ∀ t ∈ Set.Icc 0 b, P t ∈ A ∧ Q t ∈ A := by
  have e := M.join (P 1) hp.unit ne (Q 1) hq.unit
    (hp.nested 1 b zero_le_one hb) (hq.nested 1 b zero_le_one hb) hp.straight hq.straight
  have hx : x ∈ A := conv _ u _ v _ (by
    linarith [dist_triangle (P b) x (Q b),dist_triangle x z (Q b)])
  have hz : z ∈ A := conv _ u _ v _ (by
    linarith [dist_triangle (P b) z (Q b),dist_triangle (P b) x z])
  intro t ht
  exact ⟨conv _ hx _ u _ (hp.nested t b ht.1 ht.2),conv _ hz _ v _ (hq.nested t b ht.1 ht.2)⟩

variable {G : Type u} [Group G] [TopologicalSpace G] [MulAction G T]
    {K : Subgroup G} [CompactSpace K]

theorem both_rays (P Q : ℝ → T) {A : Set T} (closed : IsClosed A)
    (cont : ∀ y : T, Continuous (fun g : K => g.val⁻¹ • y))
    (each : ∀ b : ℝ, 1 ≤ b → ∃ g ∈ K, ∀ t ∈ Set.Icc 0 b, P t ∈ g • A ∧ Q t ∈ g • A) :
    ∃ g ∈ K, ∀ t : ℝ, 0 ≤ t → P t ∈ g • A ∧ Q t ∈ g • A := by
  let R := fun t : ℝ => (P |t|, Q |t|)
  have ct (y : T × T) : Continuous (fun g : K => g.val⁻¹ • y) :=
    (cont y.1).prodMk (cont y.2)
  have fin (n : ℕ) : ∃ g ∈ K, ∀ t : ℝ, |t| ≤ n → g⁻¹ • R t ∈ A ×ˢ A := by
    obtain ⟨g,hg,ok⟩ := each (n+1) (by simp)
    refine ⟨g,hg,fun t ht => ?_⟩
    obtain ⟨l,r⟩ := ok |t| ⟨abs_nonneg _,ht.trans (le_add_of_nonneg_right zero_le_one)⟩
    exact ⟨Set.mem_smul_set_iff_inv_smul_mem.mp l,Set.mem_smul_set_iff_inv_smul_mem.mp r⟩
  obtain ⟨g,hg,ok⟩ := whole_line R (closed.prod closed) ct fin
  refine ⟨g,hg,fun t ht => ?_⟩
  have y := ok t
  unfold R at y
  rw [abs_of_nonneg ht] at y
  exact ⟨Set.mem_smul_set_iff_inv_smul_mem.mpr y.1,Set.mem_smul_set_iff_inv_smul_mem.mpr y.2⟩

end CuspidalInduction
