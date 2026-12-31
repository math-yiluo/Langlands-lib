import Langlands.Representation.CuspidalInduction.Depth
/-! The lower inclusion in Lemma 2.6 from the weak root subgroup formula.

We work in a single apartment, or any continuous parametrization of its closed
alcove. All relative roots are retained, including a double root if present. -/
noncomputable section
namespace CuspidalInduction
variable {κ : Type*} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G] {C : Type v} [TopologicalSpace C]
    {I : Type w} [Finite I]

theorem nearby_strict_of_root_shift
    (J K : C → ℝ≥0 → Subgroup G) (Z : ℝ≥0 → Subgroup G)
    (U : C → I → ℝ → Subgroup G) (δ : C → C → I → ℝ)
    (weak : ∀ x s, J x s = Z s ⊔ ⨆ i, U x i s)
    (central : Antitone Z) (root : ∀ x i, Antitone (U x i))
    (shift : ∀ x y i r, U y i r = U x i (r - δ x y i))
    (small : ∀ x i, Tendsto (fun y => δ x y i) (𝓝 x) (𝓝 0))
    (plateau : ∀ x r, ∃ t > r, J x t = K x r)
    (strict : ∀ x r s, r < s → J x s ≤ K x r) (p : C × ℝ≥0) :
    ∀ᶠ q : C × ℝ≥0 in 𝓝 p, K p.1 p.2 ≤ K q.1 q.2 := by
  obtain ⟨t,ht,he⟩ := plateau p.1 p.2
  obtain ⟨s,hs,hs'⟩ := exists_between ht
  have uniform : ∀ᶠ y in 𝓝 p.1, ∀ i, (s : ℝ) - δ p.1 y i < t := by
    apply eventually_all.mpr
    intro i
    have e : Tendsto (fun y => (s : ℝ) - δ p.1 y i) (𝓝 p.1) (𝓝 ((s : ℝ) - 0)) :=
      tendsto_const_nhds.sub (small p.1 i)
    exact e.eventually_lt_const (by simpa only [sub_zero] using NNReal.coe_lt_coe.mpr hs')
  filter_upwards [(continuous_fst.tendsto p).eventually uniform,
    (continuous_snd.tendsto p).eventually_lt_const hs] with q hq hqs
  refine le_trans ?_ (strict q.1 q.2 s hqs)
  rw [← he,weak,weak]
  refine sup_le_sup (central hs'.le) (iSup_mono fun i => ?_)
  rw [shift p.1 q.1 i s]
  exact root p.1 i (hq i).le

/-- The eventual inclusion is needed only inside the compact chart. -/
theorem root_shift_depth [CompactSpace C] {X : Type z} [MulAction G X]
    {V : Type*} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    (K : X → ℝ≥0 → Subgroup G) (chart : C → X)
    (meets : ∀ x : X, ∃ (g : G) (c : C), g • x = chart c)
    (equiv : ∀ (g : G) (x : X) (s : ℝ≥0),
      K (g • x) s = (K x s).map (MulAut.conj g).toMonoidHom)
    (J : C → ℝ≥0 → Subgroup G) (Z : ℝ≥0 → Subgroup G)
    (U : C → I → ℝ → Subgroup G) (δ : C → C → I → ℝ)
    (weak : ∀ x s, J x s = Z s ⊔ ⨆ i, U x i s)
    (central : Antitone Z) (root : ∀ x i, Antitone (U x i))
    (shift : ∀ x y i r, U y i r = U x i (r - δ x y i))
    (small : ∀ x i, Tendsto (fun y => δ x y i) (𝓝 x) (𝓝 0))
    (plateau : ∀ x r, ∃ t > r, J x t = K (chart x) r)
    (strict : ∀ x r s, r < s → J x s ≤ K (chart x) r)
    (hne : (depths π K).Nonempty) : IsLeast (depths π K) (depth π K) :=
  depth_attained chart meets equiv
    (nearby_strict_of_root_shift J (fun x => K (chart x)) Z U δ weak
      central root shift small plateau strict) hne

end CuspidalInduction
