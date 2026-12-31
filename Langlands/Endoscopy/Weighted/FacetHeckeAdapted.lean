import Langlands.Endoscopy.Weighted.FacetIwahoriMotion
import Langlands.Endoscopy.Weighted.FacetAlcoveRigidity
import Langlands.Endoscopy.Weighted.FacetFaceDirection

/-! # Rational directions and incident alcoves for the Hecke indices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard Filter _root_.Topology

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v l : ToralPoint D ℚ}

namespace Transport

private theorem perturb_root (x y : ℚ) : ∀ᶠ s in 𝓝 (0 : ℚ),
    (x < 0 → x + s * y < 0) ∧ (x + s * y = 0 → x = 0) := by
  have h : Tendsto (fun s : ℚ => x + s * y) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun s : ℚ => x + s * y) by fun_prop).tendsto 0
  rcases lt_trichotomy x 0 with hx | hx | hx
  · filter_upwards [h.eventually_lt_const hx] with s hs
    exact ⟨fun _ => hs, fun he => (hs.ne he).elim⟩
  · exact Eventually.of_forall fun _ => ⟨fun hn => (hn.ne hx).elim, fun _ => hx⟩
  · filter_upwards [h.eventually_const_lt hx] with s hs
    exact ⟨fun hn => (not_lt_of_ge hx.le hn).elim, fun he => (hs.ne' he).elim⟩

/-- Refine a rational direction to a relative chamber without changing the
negative signs of the given direction. -/
theorem exists_regular_refinement (hl : t.RationalDirection l) :
    ∃ m, t.RationalDirection m ∧
      (∀ a : R, m (D.datum.root a) = 0 → a.val ∈ t.minimalRoots) ∧
      ∀ a : R, l (D.datum.root a) < 0 → m (D.datum.root a) < 0 := by
  classical
  have aux (S : Finset R) : ∃ m, t.RationalDirection m ∧
      (∀ a ∈ S, m (D.datum.root a) = 0 → a.val ∈ t.minimalRoots) ∧
      ∀ a : R, l (D.datum.root a) < 0 → m (D.datum.root a) < 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨l, hl, by simp, fun _ h => h⟩
    | @insert a S _ ih =>
      obtain ⟨m, hm, hr, hn⟩ := ih
      by_cases ha : m (D.datum.root a) = 0 → a.val ∈ t.minimalRoots
      · exact ⟨m, hm, (Finset.forall_mem_insert a S _).mpr ⟨ha, hr⟩, hn⟩
      obtain ⟨ha₀, ha'⟩ := not_imp.mp ha
      have hd : ∃ d, t.RationalDirection d ∧ d (D.datum.root a) ≠ 0 := by
        by_contra! h
        exact ha' ⟨a.property, h⟩
      obtain ⟨d, hd, hd'⟩ := hd
      have h : ∀ᶠ s in 𝓝 (0 : ℚ), ∀ b : R,
          (m (D.datum.root b) < 0 → (m + s • d) (D.datum.root b) < 0) ∧
          ((m + s • d) (D.datum.root b) = 0 → m (D.datum.root b) = 0) := by
        apply eventually_all.mpr
        intro b
        simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using
          perturb_root (m (D.datum.root b)) (d (D.datum.root b))
      obtain ⟨x, y, ⟨hx, hy⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
      obtain ⟨s, hs, hs'⟩ := exists_between hy
      have he := hsub (show s ∈ Set.Ioo x y from ⟨hx.trans hs, hs'⟩)
      refine ⟨m + s • d, ?_, (Finset.forall_mem_insert a S _).mpr ⟨?_, ?_⟩,
        fun b hb => (he b).1 (hn b hb)⟩
      · intro τ χ
        simp only [LinearMap.add_apply, LinearMap.smul_apply, hm τ χ, hd τ χ]
      · intro hzero
        rw [LinearMap.add_apply, ha₀, zero_add, LinearMap.smul_apply, smul_eq_mul] at hzero
        exact (mul_ne_zero hs.ne' hd' hzero).elim
      · exact fun b hb hb₀ => hr b hb ((he b).2 hb₀)
  let := Fintype.ofFinite R
  obtain ⟨m, hm, hr, hn⟩ := aux Finset.univ
  exact ⟨m, hm, fun a => hr a (Finset.mem_univ _), hn⟩

end Transport

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P}

namespace Chart.Realizes

/-- A sufficiently short positive displacement in a relatively regular
invariant direction lies in an alcove incident to the starting position. -/
theorem exists_incident (ht : C.Realizes t) (hv : t.Position v)
    (hl : t.RationalDirection l)
    (hr : ∀ a : R, l (D.datum.root a) = 0 → a.val ∈ t.minimalRoots) :
    ∃ s : ℚ, 0 < s ∧ t.Regular (v + s • l) ∧ t.InClosure v (v + s • l) := by
  obtain ⟨e, he, hg⟩ := ht.wall_grid
  have h : ∀ᶠ s in 𝓝 (0 : ℚ), ∀ a : R,
      OnGrid e ((v + s • l) (D.datum.root a)) →
        (v + s • l) (D.datum.root a) = v (D.datum.root a) := by
    apply eventually_all.mpr
    intro a
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using
      grid_near he (v (D.datum.root a)) (l (D.datum.root a))
  obtain ⟨x, y, ⟨hx, hy⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨s, hs, hs'⟩ := exists_between hy
  have avoid (b : ℚ) (hb : 0 < b) (hbs : b ≤ s) (H) (hH : t.IsWall H) : v + b • l ∉ H := by
    obtain ⟨a, c, rfl, hc⟩ := hg H hH
    rintro ⟨hp, heq⟩
    have hval := hsub (show b ∈ Set.Ioo x y from ⟨hx.trans hb, hbs.trans_lt hs'⟩) a
      (by rw [heq]; exact hc)
    rw [LinearMap.add_apply, add_eq_left, LinearMap.smul_apply, smul_eq_mul] at hval
    have hmin := hr a ((mul_eq_zero.mp hval).resolve_left hb.ne')
    obtain ⟨_, _, _, _, w, hw, hne⟩ := hH
    obtain ⟨d, hd, hd'⟩ := ht.exists_direction_sub hw hp
    have hd₀ := hmin.2 d hd
    rw [hd' a, LinearMap.sub_apply, sub_eq_zero] at hd₀
    exact hne ⟨hw, hd₀.trans heq⟩
  refine ⟨s, hs, ⟨?_, avoid s hs le_rfl⟩, ?_⟩
  · intro τ a
    simp only [LinearMap.add_apply, LinearMap.smul_apply, ← t.root τ a,
      hl τ (D.datum.root a)]
    rw [add_right_comm, t.root, hv τ a]
  · intro H hH z hz hzH
    rw [segment_eq_image'] at hz
    obtain ⟨b, ⟨hb, hb'⟩, rfl⟩ := hz
    rcases hb.eq_or_lt with hb | hb
    · simp [← hb]
    · simp only [add_sub_cancel_left, smul_smul] at hzH
      exact (avoid _ (mul_pos hb hs) (mul_le_of_le_one_left hs.le hb') H hH hzH).elim

/-- An incident alcove at `v` retaining all negative signs towards `v₀`. -/
theorem exists_lowerAlcove (ht : C.Realizes t) (h₀ : t.Position v₀) (hv : t.Position v) :
    ∃ p, t.LowerAlcove v₀ v p := by
  obtain ⟨l, hl, he⟩ := ht.exists_direction_sub h₀ hv
  obtain ⟨m, hm, hr, hn⟩ := Transport.exists_regular_refinement hl
  obtain ⟨s, hs, hp, hc⟩ := ht.exists_incident hv hm hr
  refine ⟨_, hp, hc, fun a _ ha => ?_⟩
  rw [add_sub_cancel_left, LinearMap.smul_apply, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hs (hn a (by rwa [he a]))

end Chart.Realizes

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {Y : Inherited t S W v₀ e P}

omit [FiniteDimensional ℝ V] in
/-- Choose a base alcove whose positive relative roots belong to the given parabolic. -/
theorem Inherited.Parabolic.exists_adapted (J : Y.Parabolic T q) (h₀ : t.Position v₀) :
    ∃ c₀, t.Adapted v₀ c₀ q := by
  obtain ⟨μ, hμ, -, hq⟩ := J.exists_signed_direction
  let l : ToralPoint D ℚ := (Algebra.linearMap ℤ ℚ).comp μ
  have hl : t.RationalDirection l := by
    intro τ χ
    simp only [l, LinearMap.comp_apply, hμ τ χ]
  obtain ⟨m, hm, hr, hn⟩ := Transport.exists_regular_refinement hl
  obtain ⟨s, hs, hp, hc⟩ := Y.realizes.exists_incident h₀ hm hr
  refine ⟨_, hp, hc, ?_, ?_⟩
  · intro a ha
    rw [add_sub_cancel_left, LinearMap.smul_apply, smul_eq_mul] at ha
    exact hr a ((mul_eq_zero.mp ha).resolve_left hs.ne')
  · intro a ha
    rw [add_sub_cancel_left, LinearMap.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hs] at ha
    apply (hq a).mpr
    by_contra! hneg
    have hn' : l (D.datum.root a) < 0 := by
      change (μ (D.datum.root a) : ℚ) < 0
      exact_mod_cast hneg
    exact not_lt_of_ge ha.le (hn a hn')

end Langlands.Endoscopy.Weighted.Facet
