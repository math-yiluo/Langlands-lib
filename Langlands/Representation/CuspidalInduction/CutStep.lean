import Langlands.Representation.CuspidalInduction.Selection
import Langlands.Representation.CuspidalInduction.Variation
import Langlands.Representation.CuspidalInduction.Depth
/-! Assemble the pointwise layers from a filtration and old cells.
Several indices may share the same top cell, as they do when the apartment
varies. Local finiteness applies only to the old cells. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Filter Topology
open scoped NNReal
universe u v w a d
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d}

structure CutStep (π : Representation κ G V) (T : Type v) [TopologicalSpace T] [MulAction G T]
    (X : Type a) (I : Type d) (b : ℝ≥0) where
  smooth : IsSmooth π
  K : T → ℝ≥0 → Subgroup G
  units : ∀ x s, InvertibleProOrder κ (K x s)
  haus : T2Space G := by infer_instance
  td : TotallyDisconnectedSpace G := by infer_instance
  compact : ∀ x s, IsCompact (K x s : Set G)
  fixes : ∀ x s, K x s ≤ MulAction.stabilizer G x
  conjugate : ∀ g x s k, k ∈ K x s ↔ g*k*g⁻¹ ∈ K (g • x) s
  anti : ∀ x, Antitone (K x)
  nearby : ∀ p : T × ℝ≥0, ∀ᶠ q in 𝓝 p,
    K p.1 p.2 ≤ K q.1 q.2 ∧ K q.1 q.2 ≤ MulAction.stabilizer G p.1
  across : ∀ x s t, s < t → ∀ᶠ y in 𝓝 x,
    K y t ≤ K x s ∧ K x s ≤ MulAction.stabilizer G y
  old : T → Module.End κ V
  equiv : Equivariant π old
  central : ∀ x, Central (π.comp (K x b).subtype) (old x)
  region : X → Set T
  finite : LocallyFinite region
  top : I → X
  R : X → Module.End κ V
  constant : ∀ c x, x ∈ region c → old x = R c
  face : ∀ c x, x ∈ closure (region c) → ∀ v, old x (R c v) = R c v
  U : I → Subgroup G
  Q : I → Subgroup G
  move : ∀ (g : G) i, ∃ j, (∀ x, x ∈ region (top i) ↔ g • x ∈ region (top j)) ∧
    (∀ k, k ∈ U i ↔ g*k*g⁻¹ ∈ U j) ∧ (∀ k, k ∈ Q i ↔ g*k*g⁻¹ ∈ Q j)

namespace CutStep
variable {b : ℝ≥0} (A : CutStep π T X I b)

def incident (x : T) := {i : I | x ∈ closure (A.region (A.top i))}

def pair (x : T) (s : ℝ≥0) (i : I) : Factors π :=
  letI := A.haus
  letI := A.td
  let K₀ := OrbitGroup.ofCompact A.smooth (A.K x s) (A.compact x s) (A.units x s)
  ⟨A.K x s,K₀.part (A.U i ⊓ A.K x s) inf_le_right,
    K₀.part (A.Q i ⊓ A.K x s) inf_le_right,inf_le_right,inf_le_right⟩

omit [IsTopologicalGroup G] in
theorem old_at (x : T) {s : ℝ≥0} (hs : s < b) :
    Central (π.comp (A.K x s).subtype) (A.old x) :=
  Central.enlarge (A.anti x hs.le) (A.central x) (by
    intro g v
    have he := A.equiv g.val x v
    rw [MulAction.mem_stabilizer_iff.mp (A.fixes x _ g.property)] at he
    exact he)

def layer (x : T) {s : ℝ≥0} (hs : s < b) : Layer π (A.K x s) (A.incident x) where
  R i := A.R (A.top i.val)
  D i := A.pair x s i.val
  same _ := rfl
  central i := central_at_incident A.equiv (fun z => A.K z b) A.central i.property
    (A.constant _) (A.across x s b hs)

def value (x : T) (s : ℝ≥0) : Submodule κ V :=
  ⨆ i : A.incident x, (A.pair x s i.val).spaceOn (A.R (A.top i.val)).range

theorem value_eq (x : T) {s : ℝ≥0} (hs : s < b) :
    A.value x s = (A.layer x hs).space := rfl

theorem downward (x : T) {s : ℝ≥0} (hs : s < b) :
    A.value x s ≤ (A.old x).range :=
  (A.layer x hs).below _ fun i => A.face _ x i.property

omit [IsTopologicalGroup G] in
theorem lowerStar (x : T) : ∀ᶠ y in 𝓝 x, A.incident y ⊆ A.incident x :=
  (A.finite.closure.eventually_subset (fun _ => isClosed_closure) x).mono
    fun _ sub _ h => sub h

variable [ContinuousConstSMul G T]

theorem moves (x y : T) {s : ℝ≥0} (hs : s < b) (g : G) (h : g • x = y) :
    (A.layer x hs).Moves (A.layer y hs) g := by
  subst y
  intro i
  obtain ⟨j,reg,hU,hQ⟩ := A.move g i.val
  have hi : x ∈ closure (A.region (A.top i.val)) := i.property
  have hj : g • x ∈ closure (A.region (A.top j)) :=
    (show Set.MapsTo (fun t => g • t) (A.region (A.top i.val)) (A.region (A.top j))
      from fun t ht => (reg t).mp ht).closure (continuous_const_smul g) hi
  refine ⟨⟨j,hj⟩,⟨A.conjugate g x s,?_,?_⟩,?_⟩
  · intro k
    exact and_congr (hU k) (A.conjugate g x s k)
  · intro k
    exact and_congr (hQ k) (A.conjugate g x s k)
  obtain ⟨t,ht⟩ := (mem_closure_iff_frequently.mp hi).exists
  intro v
  have he := A.equiv g t v
  rw [A.constant _ t ht,A.constant _ _ ((reg t).mp ht)] at he
  exact he.symm

theorem stable (x : T) {s : ℝ≥0} (hs : s < b) :
    Stable π (MulAction.stabilizer G x) (A.value x s) :=
  (A.layer x hs).stabilizer _ fun g hg => A.moves x x hs g (MulAction.mem_stabilizer_iff.mp hg)

theorem bound {x y : T} {s t : ℝ≥0} (hs : s < b) (ht : t < b)
    (le : A.K x s ≤ A.K y t) (fix : A.K y t ≤ MulAction.stabilizer G x)
    (star : A.incident y ⊆ A.incident x) : A.value y t ≤ A.value x s := by
  apply (A.layer x hs).compare (A.layer y ht) (A.stable x hs) fix
  intro j
  exact ⟨⟨j.val,star j.property⟩,inf_le_inf_left _ le,inf_le_inf_left _ le,rfl⟩

theorem increase {s t : ℝ≥0} (st : s ≤ t) (ht : t < b) (x : T) :
    A.value x s ≤ A.value x t :=
  A.bound ht (st.trans_lt ht) (A.anti x st) (A.fixes x s) (Set.Subset.refl _)

theorem variation (p : T × ℝ≥0) (hp : p.2 < b) :
    ∀ᶠ q in 𝓝 p, A.value q.1 q.2 ≤ A.value p.1 p.2 := by
  filter_upwards [A.nearby p,(continuous_fst.tendsto p).eventually (A.lowerStar p.1),
    (continuous_snd.tendsto p).eventually_lt_const hp] with q hq hj ht
  exact A.bound hp ht hq.1 hq.2 hj

end CutStep
end CuspidalInduction
