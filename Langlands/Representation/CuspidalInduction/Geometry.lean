import Langlands.Representation.CuspidalInduction.PositiveDrop
import Langlands.Representation.CuspidalInduction.Assembly

/-! Fixed geometric input for iteration. An earlier depth is retained
as a cut when we move to a new one. All systems are on the same set of
points, even when successive subdivisions have different carriers. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] {T : Type v} [TopologicalSpace T] [MulAction G T]

def Strata.face (A : Strata T) (x y : T) := x ∈ closure (A.cell y)

/-- A subdivision, possibly with auxiliary cuts, and its apartments
along positive-dimensional cells. -/
structure Grid (G : Type u) [Group G] [TopologicalSpace G]
    (T : Type v) [TopologicalSpace T] [MulAction G T] (J : T → Subgroup G) where
  A : Strata T
  C : FlatCover J
  constant : ∀ x y, y ∈ A.cell x → J y = J x
  rank : ∀ g : G, ∀ x : T, A.grade (g • x) = A.grade x
  cells : ∀ g : G, ∀ x t : T, t ∈ A.cell x ↔ g • t ∈ A.cell (g • x)
  cover : ∀ x, 0 < A.grade x → (C.offers (A.cell x)).Nonempty
  moves : ∀ (g : G) x, ∀ F ∈ C.offers (A.cell x),
    ∃ B ∈ C.offers (A.cell (g • x)), MovesGroup g F.U B.U ∧ MovesGroup g F.Q B.Q

structure Geometry (G : Type u) [Group G] [TopologicalSpace G]
    (T : Type v) [TopologicalSpace T] [MulAction G T] where
  K : T → ℝ≥0 → Subgroup G
  J : T → ℝ≥0 → Subgroup G
  compact : ∀ x s, IsCompact (K x s : Set G)
  isOpen : ∀ x s, IsOpen (K x s : Set G)
  fixes : ∀ x s, K x s ≤ MulAction.stabilizer G x
  conj : ∀ g x s, MovesGroup g (K x s) (K (g • x) s)
  weak : ∀ x, Antitone (J x)
  strict : ∀ x r g, g ∈ K x r ↔ ∃ t > r, g ∈ J x t
  left : ∀ x s, 0 < s → ∃ r < s, ∀ t, r < t → t ≤ s → J x t = J x s
  basis : ∀ x, (𝓝 (1 : G)).HasBasis (fun _ : ℝ≥0 => True) (fun s => (K x s : Set G))
  nearby : ∀ p : T × ℝ≥0, ∀ᶠ q in 𝓝 p,
    K p.1 p.2 ≤ K q.1 q.2 ∧ K q.1 q.2 ≤ MulAction.stabilizer G p.1
  across : ∀ x s t, s < t → ∀ᶠ y in 𝓝 x,
    K y t ≤ K x s ∧ K x s ≤ MulAction.stabilizer G y
  alcove : Set T
  closed : IsCompact alcove
  meets : ∀ x : T, ∃ g : G, g • x ∈ alcove
  seg : T → T → Set T
  arcs : HasArcs seg
  singleton : ∀ x y, y ∈ seg x x → y = x
  along : ∀ s x z, x ≠ z → ∀ y ∈ seg x z, Along (K x s) (K y s) (K z s)
  grid : ∀ b : ℝ≥0, List ℝ≥0 → Grid G T (fun x => K x b)
  refines : ∀ b l s, s < b → (grid b l).A.Refined (grid s (b :: l)).A

namespace Geometry
variable (D : Geometry G T)

instance cp (b : ℝ≥0) (x : T) : CompactSpace (D.K x b) :=
  isCompact_iff_compactSpace.mp (D.compact x b)

def InvertibleLevels (κ : Type uk) [Field κ] : Prop :=
  ∀ x s, Compact.InvertibleProOrder κ (D.K x s)

def groupAt (units : D.InvertibleLevels κ) (b : ℝ≥0) (x : T) : CompactOpenData κ G :=
  ⟨D.K x b,D.isOpen x b,D.compact x b,units x b⟩

theorem antitone (x : T) : Antitone (D.K x) := by
  intro s t le g hg
  obtain ⟨u,hu,h⟩ := (D.strict x t g).mp hg
  exact (D.strict x s g).mpr ⟨u,le.trans_lt hu,h⟩

include D in
theorem openStab [IsTopologicalGroup G] (x : T) :
    IsOpen (MulAction.stabilizer G x : Set G) :=
  Subgroup.isOpen_mono (D.fixes x 0) (D.isOpen x 0)

theorem conjugates (g : G) (x : T) (s : ℝ≥0) :
    D.K (g • x) s = (D.K x s).map (MulAut.conj g).toMonoidHom := by
  ext k
  constructor
  · intro h
    have e : g*(g⁻¹*k*g)*g⁻¹ = k := by simp [mul_assoc]
    exact ⟨g⁻¹*k*g,(D.conj g x s _).mpr (by rw [e];exact h),e⟩
  rintro ⟨a,ha,rfl⟩
  exact (D.conj g x s a).mp ha

theorem encounters (x : T) : ∃ (g : G) (c : D.alcove), g • x = c.val := by
  obtain ⟨g,hg⟩ := D.meets x
  exact ⟨g,⟨g • x,hg⟩,rfl⟩

theorem depth_min [Nonempty T] {V : Type w} [AddCommGroup V] [Module κ V]
    [Nontrivial V] {π : Representation κ G V} (smooth : IsSmooth π) :
    IsLeast (depths π D.K) (depth π D.K) := by
  let _ := isCompact_iff_compactSpace.mp D.closed
  apply depth_attained (fun c : D.alcove => c.val) D.encounters D.conjugates
  · intro p
    have t := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).tendsto p
    exact (t.eventually (D.nearby (p.1.val,p.2))).mono fun _ h => h.1
  exact nonempty_depths smooth (Classical.arbitrary T) (D.basis _)

theorem nested (b : ℝ≥0) (l : List ℝ≥0) {x y : T} (h : (D.grid b l).A.face x y) :
    D.K x b ≤ D.K y b := by
  have ht : Tendsto (fun t : T => (t,b)) (𝓝 x) (𝓝 (x,b)) :=
    (continuous_id.prodMk continuous_const).tendsto x
  exact face_le (fun z => D.K z b) ((ht.eventually (D.nearby (x,b))).mono fun _ h => h.1)
    h ((D.grid b l).constant y)

end Geometry
end CuspidalInduction
