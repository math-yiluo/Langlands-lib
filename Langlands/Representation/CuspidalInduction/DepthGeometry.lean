import Langlands.Representation.CuspidalInduction.Movement

/-! The strict filtration and its compact set of orbit representatives. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] {T : Type v} [TopologicalSpace T] [MulAction G T]

structure DepthGeometry (G : Type u) [Group G] [TopologicalSpace G]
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
  finite : ∀ s, ((fun x => K x s) '' alcove).Finite

namespace DepthGeometry
variable (D : DepthGeometry G T)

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

/-- A locally finite subdivision constant at the given cut supplies finiteness. -/
theorem finite_of_cells (C : Set T) (hc : IsCompact C) (K : T → Subgroup G)
    (cell : T → Set T) (loc : LocallyFinite (fun c : Set.range cell => c.val))
    (inside : ∀ x, x ∈ cell x) (same : ∀ x y, y ∈ cell x → K y = K x) :
    (K '' C).Finite := by
  let I := {c : Set.range cell | (c.val ∩ C).Nonempty}
  have fin : I.Finite := loc.finite_nonempty_inter_compact hc
  let rep : Set.range cell → T := fun c => c.property.choose
  apply (fin.image (fun c => K (rep c))).subset
  rintro _ ⟨x,hx,rfl⟩
  let i : Set.range cell := ⟨cell x,x,rfl⟩
  have he : cell (rep i) = cell x := i.property.choose_spec
  exact ⟨i,⟨x,inside x,hx⟩,(same (rep i) x (by rw [he]; exact inside x)).symm⟩

end DepthGeometry
end CuspidalInduction
