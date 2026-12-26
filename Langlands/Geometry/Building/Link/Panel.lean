import Langlands.Geometry.Building.Link.Coxeter

/-! # Thin panels at missing wall directions -/

noncomputable section

namespace Langlands.Geometry.Building.Link

open AffineRootSystem Set

variable {V A X ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace A] [NormedAddTorsor V A] [MetricSpace X] {x : X}
  {Ψ : Set (A →ᵃ[ℝ] ℝ)} {a : Module.Dual ℝ V} {u : V}

/-- Exactly one distinct root hyperplane contains the vector. At zero this
condition describes the empty panel of a rank-one model. -/
structure PanelAt (Φ : Set (Module.Dual ℝ V)) (a : Module.Dual ℝ V) (u : V) : Prop where
  root : a ∈ Φ
  zero : a u = 0
  wall : ∀ b ∈ Φ, b u = 0 → a.ker ≤ b.ker

theorem PanelAt.ker_eq (h : PanelAt (derivativeRoots Ψ) a u)
    (hΨ : IsLocallyFiniteReflectionArrangement Ψ) {b : Module.Dual ℝ V}
    (hb : b ∈ derivativeRoots Ψ) (hz : b u = 0) : a.ker = b.ker := by
  obtain ⟨ψ, hψ, rfl⟩ := h.root
  obtain ⟨z, hz'⟩ := hΨ.exists_isCoroot ψ hψ
  have hk := h.wall b hb hz
  have he := eq_smul_of_ker_le hz'.1 hk
  have hn : b z / 2 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at he
    obtain ⟨η, hη, rfl⟩ := hb
    exact hΨ.linear_ne_zero η hη he
  refine le_antisymm hk fun y hy => ?_
  rw [LinearMap.mem_ker, he, LinearMap.smul_apply, smul_eq_mul] at hy
  exact (mul_eq_zero.mp hy).resolve_left hn

theorem PanelAt.zero_ker (h : PanelAt (derivativeRoots Ψ) a (0 : V))
    (hΨ : IsLocallyFiniteReflectionArrangement Ψ) : a.ker = ⊥ := by
  apply eq_bot_iff.mpr
  intro y hy
  change y = 0
  apply eq_of_derivatives hΨ
  intro b hb
  rw [map_zero]
  exact h.wall b hb (map_zero b) hy

theorem PanelAt.same (h : PanelAt (derivativeRoots Ψ) a u)
    (hΨ : IsLocallyFiniteReflectionArrangement Ψ) {v w : V}
    (hv : Below (derivativeRoots Ψ) u v) (hw : Below (derivativeRoots Ψ) u w)
    (hs : SignType.sign (a v) = SignType.sign (a w)) :
    ∀ b ∈ derivativeRoots Ψ, SignType.sign (b v) = SignType.sign (b w) := by
  intro b hb
  by_cases hz : b u = 0
  · obtain ⟨ψ, hψ, rfl⟩ := h.root
    obtain ⟨z, hz'⟩ := hΨ.exists_isCoroot ψ hψ
    have he := eq_smul_of_ker_le hz'.1 (h.wall b hb hz)
    rw [he, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      sign_mul, sign_mul, hs]
  have hn := mt sign_eq_zero_iff.mp hz
  exact ((hv b hb).resolve_left hn).symm.trans ((hw b hb).resolve_left hn)

private theorem normalize_sign {y : V} (hy : y ≠ 0) :
    ∃ p : Sphere V, ∀ b : Module.Dual ℝ V, SignType.sign (b p.val) = SignType.sign (b y) := by
  have hn := norm_pos_iff.mpr hy
  refine ⟨⟨‖y‖⁻¹ • y, by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hn).le,
    inv_mul_cancel₀ hn.ne']⟩, fun b => ?_⟩
  change SignType.sign (b (‖y‖⁻¹ • y)) = _
  rw [map_smul b, smul_eq_mul, sign_mul, sign_pos (inv_pos.mpr hn), one_mul]

theorem PanelAt.side (h : PanelAt (derivativeRoots Ψ) a u)
    (hΨ : IsLocallyFiniteReflectionArrangement Ψ) {y : V} (hy : Regular (derivativeRoots Ψ) y) :
    ∃ v : Sphere V, Regular (derivativeRoots Ψ) v.val ∧ Below (derivativeRoots Ψ) u v.val ∧
      SignType.sign (a v.val) = SignType.sign (a y) := by
  by_cases hu : u = 0
  · subst u
    have hn : y ≠ 0 := fun he => hy a h.root (by rw [he, map_zero])
    obtain ⟨v, hv⟩ := normalize_sign hn
    refine ⟨v, ?_, fun b _ => .inl (sign_eq_zero_iff.mpr (map_zero b)), hv a⟩
    intro b hb hz
    exact hy b hb (sign_eq_zero_iff.mp ((hv b).symm.trans (sign_eq_zero_iff.mpr hz)))
  obtain ⟨p, hp⟩ := normalize_sign hu
  obtain ⟨v, hv, hv', hs⟩ := perturb hΨ.finite_derivativeRoots p hy
  have hup : Below (derivativeRoots Ψ) u p.val := fun b _ => .inr (hp b).symm
  exact ⟨v, hv, hup.trans hv', hs a h.root
    (sign_eq_zero_iff.mp ((hp a).trans (sign_eq_zero_iff.mpr h.zero)))⟩

namespace Atlas

variable {E : Atlas V A X ι} (c d : E.Based x)

/-- A wall direction missing from the arrangement through the base point. -/
def Based.Missing (a : Module.Dual ℝ V) : Prop :=
  ∀ ψ ∈ vanishingRoots E.roots c.base, a.ker ≠ ψ.linear.ker

/-- A point regular for the affine arrangement stays regular in any other
apartment containing it. Thus the overlap contains its entire closed chamber. -/
private theorem Based.carry_regular {p q b : A}
    (he : E.chart d.index p = E.chart c.index b)
    (hb : ∀ ψ ∈ E.roots, ψ b ≠ 0) (hp : p ∈ facetClosure E.roots q) :
    E.chart d.index q ∈ range (E.chart c.index) := by
  obtain ⟨e, he', heq⟩ := E.change c.index d.index
  have h0 := heq b p he.symm
  refine E.subcomplex d.index c.index p ⟨b, he.symm⟩ q ?_
  intro ψ hψ
  have hne : ψ p ≠ 0 := by
    rw [← h0]
    exact hb _ ((comp_mem_iff he'.1 ψ).mpr hψ)
  exact .inr ((hp ψ hψ).resolve_left (mt sign_eq_zero_iff.mp hne)).symm

variable [FiniteDimensional ℝ V]

theorem Based.contains_above {p : Sphere V} (h : PanelAt (derivativeRoots E.roots) a p.val)
    (hm : c.Missing a) {q : Direction x} (hq : E.face (c.dir p) ⊆ E.face q) : q ∈ range c.dir := by
  obtain ⟨r, hr⟩ := E.exists_small x
  obtain ⟨e, v, w, hv, rfl⟩ := E.common_dir (c.dir p) q
  rw [← hv, e.face_le_iff] at hq
  rw [← hr.mem_iff c, hr.step_dir, c.range_point]
  refine c.carry_regular e (hr.extend hv) ?_ (hr.specialize e hq hr.pos le_rfl hr.pos le_rfl)
  intro ψ hψ hz
  have h0 := hr.incident c p hr.pos le_rfl ψ hψ
  rw [hz, sign_zero, or_self, sign_eq_zero_iff] at h0
  rw [GalleryGeometry.apply_smul_vadd, h0, zero_add] at hz
  exact hm ψ ⟨hψ, h0⟩ (h.ker_eq E.arrangement (linear_mem_derivativeRoots hψ)
    ((mul_eq_zero.mp hz).resolve_left hr.pos.ne'))

theorem Based.contains_all (h : PanelAt (derivativeRoots E.roots) a (0 : V))
    (hm : c.Missing a) (q : Direction x) : q ∈ range c.dir := by
  obtain ⟨r, hr⟩ := E.exists_small x
  obtain ⟨e, v, rfl⟩ := E.covers q
  rw [← hr.mem_iff c, hr.step_dir, c.range_point]
  refine c.carry_regular e (e.at_base.trans c.at_base.symm) ?_
    (hr.incident e v hr.pos le_rfl)
  exact fun ψ hψ hz => hm ψ ⟨hψ, hz⟩
    (h.ker_eq E.arrangement (linear_mem_derivativeRoots hψ) (map_zero _))

/-- Exactly two distinct chambers contain the set. -/
def Thin (E : Atlas V A X ι) (F : Set (Direction x)) : Prop :=
  ∃ C D, C ≠ D ∧ E.chambersAbove F = {C, D}

private theorem Based.thin_of_sign_test (h : PanelAt (derivativeRoots E.roots) a u)
    (F : Set (Direction x))
    (hall : ∀ q, F ⊆ E.face q → q ∈ range c.dir)
    (ht : ∀ v : Sphere V, F ⊆ E.face (c.dir v) ↔ Below (derivativeRoots E.roots) u v.val) :
    E.Thin F := by
  obtain ⟨y, hy⟩ := exists_regular E.arrangement
  have hn : Regular (derivativeRoots E.roots) (-y) := by
    intro b hb
    rw [map_neg, neg_ne_zero]
    exact hy b hb
  obtain ⟨v, hv, hv', sv⟩ := h.side E.arrangement hy
  obtain ⟨w, hw, hw', sw⟩ := h.side E.arrangement hn
  have hz := hy a h.root
  refine ⟨E.face (c.dir v), E.face (c.dir w), ?_, ?_⟩
  · intro he
    have hs := (c.face_eq_iff _ _).mp he a h.root
    rw [sv, sw, map_neg] at hs
    rcases hz.lt_or_gt with hlt | hgt
    · rw [sign_neg hlt, sign_pos (neg_pos.mpr hlt)] at hs
      contradiction
    · rw [sign_pos hgt, sign_neg (neg_neg_of_pos hgt)] at hs
      contradiction
  ext C
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, hq⟩
    obtain ⟨q, rfl⟩ := hc.1
    obtain ⟨z, rfl⟩ := hall q hq
    have hr : Regular (derivativeRoots E.roots) z.val := by
      exact (c.chamber_iff z).mp hc
    have hsign : SignType.sign (a z.val) = SignType.sign (a y) ∨
        SignType.sign (a z.val) = SignType.sign (a (-y)) := by
      rw [map_neg]
      rcases (hr a h.root).lt_or_gt with h1 | h1 <;> rcases hz.lt_or_gt with h2 | h2
      · exact .inl ((sign_neg h1).trans (sign_neg h2).symm)
      · exact .inr ((sign_neg h1).trans (sign_neg (neg_neg_of_pos h2)).symm)
      · exact .inr ((sign_pos h1).trans (sign_pos (neg_pos.mpr h2)).symm)
      · exact .inl ((sign_pos h1).trans (sign_pos h2).symm)
    rcases hsign with he | he
    · exact .inl ((c.face_eq_iff _ _).mpr (h.same E.arrangement ((ht _).mp hq) hv' (he.trans sv.symm)))
    · exact .inr ((c.face_eq_iff _ _).mpr (h.same E.arrangement ((ht _).mp hq) hw' (he.trans sw.symm)))
  · rintro (rfl | rfl)
    · exact ⟨(c.chamber_iff v).mpr hv, (ht v).mpr hv'⟩
    · exact ⟨(c.chamber_iff w).mpr hw, (ht w).mpr hw'⟩

theorem Based.thin_panel {p : Sphere V} (h : PanelAt (derivativeRoots E.roots) a p.val)
    (hm : c.Missing a) : E.Thin (E.face (c.dir p)) :=
  c.thin_of_sign_test h _ (fun _ => c.contains_above h hm) (c.face_le_iff p)

theorem Based.thin_empty (h : PanelAt (derivativeRoots E.roots) a (0 : V))
    (hm : c.Missing a) : E.Thin (∅ : Set (Direction x)) := by
  apply c.thin_of_sign_test h ∅ (fun q _ => c.contains_all h hm q)
  intro v
  exact ⟨fun _ b _ => .inl (sign_eq_zero_iff.mpr (map_zero b)), fun _ => empty_subset _⟩

/-- Nonempty panels are faces, with the empty panel included separately for
rank one. Its incidence set is the set of all chambers. -/
def IsPanel (E : Atlas V A X ι) (F : Set (Direction x)) : Prop :=
  (∃ (c : E.Based x) (p : Sphere V) (a : Module.Dual ℝ V),
    PanelAt (derivativeRoots E.roots) a p.val ∧ E.face (c.dir p) = F) ∨
  (F = ∅ ∧ ∃ a, PanelAt (derivativeRoots E.roots) a (0 : V))

omit [FiniteDimensional ℝ V] in
theorem IsPanel.face_of_rank {F : Set (Direction x)} (h : E.IsPanel F)
    (hr : 1 < Module.finrank ℝ V) : F ∈ E.faces x := by
  rcases h with ⟨c, p, a, _, rfl⟩ | ⟨_, a, ha⟩
  · exact ⟨_, rfl⟩
  have hi := LinearMap.ker_eq_bot.mp (ha.zero_ker E.arrangement)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at hle
  exact (hr.not_ge hle).elim

theorem Based.thin_of_missing (ha : a ∈ derivativeRoots E.roots) (hm : c.Missing a) :
    ∃ F : Set (Direction x), E.IsPanel F ∧ E.Thin F := by
  obtain ⟨z, hz, hker⟩ := generic_on_kernel E.arrangement.finite_derivativeRoots a
  by_cases h0 : z = 0
  · subst z
    have h : PanelAt (derivativeRoots E.roots) a (0 : V) := ⟨ha, hz, hker⟩
    exact ⟨∅, .inr ⟨rfl, a, h⟩, c.thin_empty h hm⟩
  obtain ⟨p, hp⟩ := normalize_sign h0
  have he (b : Module.Dual ℝ V) : b p.val = 0 ↔ b z = 0 := by
    rw [← sign_eq_zero_iff, hp, sign_eq_zero_iff]
  have h : PanelAt (derivativeRoots E.roots) a p.val :=
    ⟨ha, (he _).mpr hz, fun b hb h => hker b hb ((he _).mp h)⟩
  exact ⟨_, .inl ⟨c, p, a, h, rfl⟩, c.thin_panel h hm⟩

theorem Based.thin_of_not_special (h : ¬ IsSpecialPoint E.roots c.base) :
    ∃ F : Set (Direction x), E.IsPanel F ∧ E.Thin F := by
  rw [isSpecialPoint_iff_ker E.arrangement.linear_ne_zero] at h
  push Not at h
  obtain ⟨ψ, hψ, hm⟩ := h
  exact c.thin_of_missing (linear_mem_derivativeRoots hψ) hm

end Atlas
end Langlands.Geometry.Building.Link
