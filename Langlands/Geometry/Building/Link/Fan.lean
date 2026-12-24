import Langlands.Geometry.Building.Link.Reduced

/-! # The full Weyl fan on a space of directions -/

noncomputable section

namespace Langlands.Geometry.Building.Link

open AffineRootSystem Set Filter
open scoped _root_.Topology

variable {V A X ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace A] [NormedAddTorsor V A] [MetricSpace X] {x : X}
  {Φ : Set (Module.Dual ℝ V)} {u v z : V}

theorem Below.trans (h : Below Φ u v) (k : Below Φ v z) : Below Φ u z := by
  intro a ha
  rcases h a ha with h0 | heq
  · exact .inl h0
  rw [heq]
  exact k a ha

theorem below_antisymm_iff : Below Φ u v ∧ Below Φ v u ↔
    ∀ a ∈ Φ, SignType.sign (a u) = SignType.sign (a v) := by
  constructor
  · rintro ⟨h, k⟩ a ha
    rcases h a ha with h0 | h1
    · exact ((k a ha).elim (fun k0 => h0.trans k0.symm) Eq.symm)
    exact h1
  · exact fun h => ⟨fun a ha => .inr (h a ha), fun a ha => .inr (h a ha).symm⟩

variable {Ψ : Set (A →ᵃ[ℝ] ℝ)} {w : V ≃ₗ[ℝ] V}

theorem comp_mem_derivatives (hw : w ∈ derivativeWeylGroup Ψ)
    {a : Module.Dual ℝ V} (ha : a ∈ derivativeRoots Ψ) :
    a.comp w.toLinearMap ∈ derivativeRoots Ψ := by
  obtain ⟨ψ, hψ, rfl⟩ := ha
  obtain ⟨e, he, rfl⟩ := lift_weyl hw
  exact linear_mem_derivativeRoots ((comp_mem_iff (affineWeylGroup_le_rootStabilizer Ψ he) ψ).2 hψ)

theorem Below.map (h : Below (derivativeRoots Ψ) u v) (hw : w ∈ derivativeWeylGroup Ψ) :
    Below (derivativeRoots Ψ) (w u) (w v) :=
  fun _ ha => h _ (comp_mem_derivatives hw ha)

theorem eq_of_derivatives (hΨ : IsLocallyFiniteReflectionArrangement Ψ)
    (h : ∀ a ∈ derivativeRoots Ψ, a u = a v) : u = v := by
  have hspan : Submodule.span ℝ (derivativeRoots Ψ) ≤
      LinearMap.ker (Module.Dual.eval ℝ V (u - v)) := by
    refine Submodule.span_le.mpr fun a ha => ?_
    change a (u - v) = 0
    rw [map_sub, h a ha, sub_self]
  rw [hΨ.span_derivativeRoots_eq_top] at hspan
  exact sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ (u - v)).mp
    (fun _ => hspan Submodule.mem_top))

theorem finite_weyl (hΨ : IsLocallyFiniteReflectionArrangement Ψ) :
    Finite (derivativeWeylGroup Ψ) := by
  let : Finite (derivativeRoots Ψ) := hΨ.finite_derivativeRoots.to_subtype
  let f : derivativeWeylGroup Ψ → derivativeRoots Ψ → derivativeRoots Ψ :=
    fun g a => ⟨a.val.comp g.val.toLinearMap, comp_mem_derivatives g.property a.property⟩
  refine Finite.of_injective f ?_
  intro g k e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  exact eq_of_derivatives hΨ fun a ha =>
    DFunLike.congr_fun (congrArg Subtype.val (congrFun e ⟨a, ha⟩)) y

/-- Vectors off all walls of the linear arrangement. -/
def Regular (Φ : Set (Module.Dual ℝ V)) (v : V) : Prop := ∀ a ∈ Φ, a v ≠ 0

theorem Regular.above (h : Regular Φ u) (huv : Below Φ u v) :
    ∀ a ∈ Φ, SignType.sign (a u) = SignType.sign (a v) :=
  fun a ha => (huv a ha).resolve_left (mt sign_eq_zero_iff.mp (h a ha))

theorem Regular.map (h : Regular (derivativeRoots Ψ) u) (hw : w ∈ derivativeWeylGroup Ψ) :
    Regular (derivativeRoots Ψ) (w u) := fun _ ha => h _ (comp_mem_derivatives hw ha)

theorem exists_regular (hΨ : IsLocallyFiniteReflectionArrangement Ψ) :
    ∃ y, Regular (derivativeRoots Ψ) y := by
  let : Finite (derivativeRoots Ψ) := hΨ.finite_derivativeRoots.to_subtype
  obtain ⟨y, hy⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun a : derivativeRoots Ψ => (a : Module.Dual ℝ V)) (by
      rintro ⟨a, ψ, hψ, rfl⟩
      by_contra h
      simp only [not_exists, not_not] at h
      exact hΨ.linear_ne_zero ψ hψ (LinearMap.ext h))
  exact ⟨y, fun a ha => hy ⟨a, ha⟩⟩

/-- Resolve zero signs at a face by a small perturbation, retaining every strict sign. -/
theorem perturb (hΦ : Φ.Finite) (p : Sphere V) (hy : Regular Φ v) :
    ∃ q : Sphere V, Regular Φ q.val ∧ Below Φ p.val q.val ∧
      ∀ a ∈ Φ, a p.val = 0 → SignType.sign (a q.val) = SignType.sign (a v) := by
  have hsign : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a ∈ Φ, a p.val ≠ 0 →
      SignType.sign (a (t • v + p.val)) = SignType.sign (a p.val) := by
    refine (eventually_all_finite hΦ).2 fun a _ => ?_
    by_cases hp : a p.val = 0
    · exact Eventually.of_forall fun _ h => absurd hp h
    filter_upwards [GalleryGeometry.eventually_sign_apply_smul_vadd
      (f := a.toAffineMap) (p := p.val) hp v] with t ht _ using ht
  have hp : p.val ≠ 0 := norm_ne_zero_iff.mp (by rw [p.property]; exact one_ne_zero)
  have hcont : Continuous (fun t : ℝ => t • v + p.val) := by fun_prop
  obtain ⟨t, ht, hs, hn⟩ := GalleryGeometry.exists_pos_of_eventually
    (hsign.and ((hcont.tendsto 0).eventually_ne (by simpa using hp : (0 : ℝ) • v + p.val ≠ 0)))
  let y := t • v + p.val
  have hn' : 0 < ‖y‖ := norm_pos_iff.mpr hn
  let q : Sphere V := ⟨‖y‖⁻¹ • y, by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hn').le, inv_mul_cancel₀ hn'.ne']⟩
  have hq (a : Module.Dual ℝ V) : SignType.sign (a q.val) = SignType.sign (a y) := by
    change SignType.sign (a (‖y‖⁻¹ • y)) = _
    rw [map_smul, smul_eq_mul, sign_mul, sign_pos (inv_pos.mpr hn'), one_mul]
  have hz (a : Module.Dual ℝ V) (ha : a p.val = 0) :
      SignType.sign (a q.val) = SignType.sign (a v) := by
    rw [hq, show a y = t * a v by simp [y, ha], sign_mul, sign_pos ht, one_mul]
  refine ⟨q, ?_, ?_, fun a _ => hz a⟩
  · intro a ha h
    have h0 := sign_eq_zero_iff.mpr h
    by_cases hp' : a p.val = 0
    · rw [hz a hp', sign_eq_zero_iff] at h0
      exact hy a ha h0
    rw [hq, hs a ha hp', sign_eq_zero_iff] at h0
    exact hp' h0
  · intro a ha
    by_cases hp' : a p.val = 0
    · exact .inl (sign_eq_zero_iff.mpr hp')
    exact .inr ((hq a).trans (hs a ha hp')).symm

namespace Atlas

variable (E : Atlas V A X ι)

/-- Closed face with `p` in its relative interior, using every vector root. -/
def face (p : Direction x) : Set (Direction x) :=
  {q | ∃ (c : E.Based x) (u v : Sphere V), c.dir u = q ∧ c.dir v = p ∧
    Below (derivativeRoots E.roots) u.val v.val}

def faces (x : X) : Set (Set (Direction x)) := range (E.face (x := x))

theorem mem_face_self (p : Direction x) : p ∈ E.face p := by
  obtain ⟨c, u, rfl⟩ := E.covers p
  exact ⟨c, u, u, rfl, rfl, Below.refl _ _⟩

variable {E} (c : E.Based x) {p q : Direction x}

theorem Based.mem_face_iff (u v : Sphere V) :
    c.dir u ∈ E.face (c.dir v) ↔ Below (derivativeRoots E.roots) u.val v.val := by
  refine ⟨?_, fun h => ⟨c, u, v, rfl, rfl, h⟩⟩
  rintro ⟨d, u', v', hu, hv, h⟩
  obtain ⟨w, hw, he⟩ := d.transition_dir c
  simpa only [he _ _ hu, he _ _ hv] using h.map hw

variable [FiniteDimensional ℝ V]

theorem Based.face_subset (hp : p ∈ range c.dir) : E.face p ⊆ range c.dir := by
  rintro _ ⟨d, u, v, rfl, rfl, h⟩
  exact d.mem_of_below c hp h

theorem face_subset_iff : E.face p ⊆ E.face q ↔ p ∈ E.face q := by
  refine ⟨fun h => h (E.mem_face_self p), fun h r hr => ?_⟩
  obtain ⟨d, u, v, rfl, rfl⟩ := E.common_dir p q
  obtain ⟨z, rfl⟩ := d.face_subset (mem_range_self u) hr
  exact (d.mem_face_iff _ _).2 (((d.mem_face_iff _ _).mp hr).trans ((d.mem_face_iff _ _).mp h))

theorem Based.face_le_iff (u v : Sphere V) : E.face (c.dir u) ⊆ E.face (c.dir v) ↔
    Below (derivativeRoots E.roots) u.val v.val := by rw [face_subset_iff, c.mem_face_iff]

theorem Based.face_eq_iff (u v : Sphere V) : E.face (c.dir u) = E.face (c.dir v) ↔
    ∀ a ∈ derivativeRoots E.roots, SignType.sign (a u.val) = SignType.sign (a v.val) := by
  rw [Set.Subset.antisymm_iff, c.face_le_iff, c.face_le_iff, below_antisymm_iff]

/-- Maximal closed faces of the link. -/
def chambers (E : Atlas V A X ι) (x : X) : Set (Set (Direction x)) :=
  {C | C ∈ E.faces x ∧ ∀ F ∈ E.faces x, C ⊆ F → F = C}

theorem Based.chamber_iff (u : Sphere V) :
    E.face (c.dir u) ∈ E.chambers x ↔ Regular (derivativeRoots E.roots) u.val := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_regular E.arrangement
    obtain ⟨z, hz, hu, _⟩ := perturb E.arrangement.finite_derivativeRoots u hv
    have he := (c.face_eq_iff z u).mp (h.2 _ ⟨c.dir z, rfl⟩ ((c.face_le_iff u z).mpr hu))
    intro a ha h0
    exact hz a ha (sign_eq_zero_iff.mp ((he a ha).trans (sign_eq_zero_iff.mpr h0)))
  · intro hu
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨q, rfl⟩ hq
    obtain ⟨d, r, s, he, rfl⟩ := E.common_dir (c.dir u) q
    obtain ⟨w, hw, hw'⟩ := c.transition_dir d
    have hr := hu.map hw
    rw [hw' _ _ he.symm] at hr
    rw [← he] at hq ⊢
    exact ((d.face_eq_iff _ _).mpr (hr.above ((d.face_le_iff _ _).mp hq))).symm

/-- Chambers above a face can be taken in any specified apartment containing it. -/
theorem Based.chamber_above (u : Sphere V) :
    ∃ v : Sphere V, E.face (c.dir v) ∈ E.chambers x ∧ E.face (c.dir u) ⊆ E.face (c.dir v) := by
  obtain ⟨v, hv⟩ := exists_regular E.arrangement
  obtain ⟨z, hz, hu, _⟩ := perturb E.arrangement.finite_derivativeRoots u hv
  exact ⟨z, (c.chamber_iff _).mpr hz, (c.face_le_iff _ _).mpr hu⟩

theorem exists_chamber {F : Set (Direction x)} (hF : F ∈ E.faces x) :
    ∃ C ∈ E.chambers x, F ⊆ C := by
  obtain ⟨p, rfl⟩ := hF
  obtain ⟨d, u, rfl⟩ := E.covers p
  obtain ⟨v, hv, h⟩ := d.chamber_above u
  exact ⟨_, hv, h⟩

/-- Any two closed faces, in particular any two chambers, lie in a common apartment. -/
theorem common_faces {F G : Set (Direction x)} (hF : F ∈ E.faces x) (hG : G ∈ E.faces x) :
    ∃ d : E.Based x, F ⊆ range d.dir ∧ G ⊆ range d.dir := by
  obtain ⟨p, rfl⟩ := hF
  obtain ⟨q, rfl⟩ := hG
  obtain ⟨d, u, v, rfl, rfl⟩ := E.common_dir p q
  exact ⟨d, d.face_subset (mem_range_self _), d.face_subset (mem_range_self _)⟩

def chambersAbove (E : Atlas V A X ι) (F : Set (Direction x)) : Set (Set (Direction x)) :=
  {C | C ∈ E.chambers x ∧ F ⊆ C}

theorem Based.chambersAbove_iff (u v : Sphere V) :
    E.face (c.dir v) ∈ E.chambersAbove (E.face (c.dir u)) ↔
    Regular (derivativeRoots E.roots) v.val ∧ Below (derivativeRoots E.roots) u.val v.val :=
  and_congr (c.chamber_iff v) (c.face_le_iff u v)

end Atlas
end Langlands.Geometry.Building.Link
