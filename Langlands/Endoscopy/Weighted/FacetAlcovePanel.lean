import Langlands.Endoscopy.Weighted.FacetAlcoveClosure
import Langlands.Endoscopy.Weighted.FacetWallSeparation
import Langlands.Endoscopy.Weighted.FacetIwahoriMotion

/-! # Fixers of common panels of adjacent alcoves -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Filter
open scoped CategoryTheory.MonObj _root_.Topology

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ x y c p z : ToralPoint D ℚ} {H : Set (ToralPoint D ℚ)}

namespace Transport

private theorem position_of_wall (hH : t.IsWall H) (hp : p ∈ H) : t.Position p := by
  obtain ⟨a, q, rfl, -⟩ := hH
  exact hp.1

private theorem segment_inter_split (hx : t.Position x) (hp : t.Position p)
    (hc : t.Position c) {J : Set (ToralPoint D ℚ)} (hJ : t.IsWall J)
    (hi : (segment ℚ p c ∩ J).Nonempty) :
    (segment ℚ x p ∩ J).Nonempty ∨ (segment ℚ x c ∩ J).Nonempty := by
  obtain ⟨a, q, rfl, -⟩ := hJ
  rw [segment_inter_rootLevel_iff hp hc] at hi
  rw [segment_inter_rootLevel_iff hx hp, segment_inter_rootLevel_iff hx hc]
  grind

/-- A segment from a wall to a regular position that meets no other wall
witnesses incidence of its initial point with the alcove. -/
theorem inClosure_of_only_wall (hH : t.IsWall H) (hp : p ∈ H) (hc : t.Regular c)
    (hpc : ∀ J, t.IsWall J → (segment ℚ p c ∩ J).Nonempty → J = H) :
    t.InClosure p c := by
  intro J hJ z hz hzJ
  have he := hpc J hJ ⟨z, hz, hzJ⟩
  subst J
  have hne := hc.2 H hH
  obtain ⟨a, q, rfl, -⟩ := hH
  rw [segment_eq_image'] at hz
  obtain ⟨s, -, rfl⟩ := hz
  have heq := hzJ.2
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    hp.2] at heq
  have hs : s = 0 := by
    have hmul : s * (c (D.datum.root a) - q) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right fun h => hne ⟨hc.1, sub_eq_zero.mp h⟩
  simp [hs]

private theorem incident_of_segments (hH : t.IsWall H) (hx : t.Position x) (hp : p ∈ H)
    (hc : t.Regular c)
    (hxp : ∀ J, t.IsWall J → (segment ℚ x p ∩ J).Nonempty → J = H)
    (hxc : ∀ J, t.IsWall J → (segment ℚ x c ∩ J).Nonempty → J = H) :
    t.InClosure p c := by
  apply inClosure_of_only_wall hH hp hc
  intro J hJ hi
  exact (segment_inter_split hx (position_of_wall hH hp) hc.1 hJ hi).elim
    (hxp J hJ) (hxc J hJ)

end Transport

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P}

/-- Pointwise fixer of the part of `H` incident to both alcoves. -/
def Chart.panelFixer (C : Chart R P) (t : Transport R k) (c y : ToralPoint D ℚ)
    (H : Set (ToralPoint D ℚ)) : Subgroup (rationalPoints C.G) :=
  ⨅ p, ⨅ (_ : p ∈ H ∧ t.InClosure p c ∧ t.InClosure p y), C.fixer p

namespace Chart.Realizes

private theorem small_wall_segment (hC : C.Realizes t) (hH : t.IsWall H)
    (hx : x ∈ H) (hz : z ∈ H) (huniq : ∀ J, t.IsWall J → x ∈ J → J = H) :
    ∃ s : ℚ, 0 < s ∧ x + s • (z - x) ∈ H ∧
      ∀ J, t.IsWall J → (segment ℚ x (x + s • (z - x)) ∩ J).Nonempty → J = H := by
  have hx' := Transport.position_of_wall hH hx
  have hz' := Transport.position_of_wall hH hz
  let S := {J | t.IsWall J ∧ (segment ℚ x z ∩ J).Nonempty}
  have : Finite S := (hC.finite_walls_segment hx' hz').to_subtype
  have h : ∀ᶠ s in 𝓝 (0 : ℚ), ∀ J : S, x + s • (z - x) ∈ J.val → J.val = H := by
    apply eventually_all.mpr
    rintro ⟨J, hJ, -⟩
    change ∀ᶠ s in 𝓝 (0 : ℚ), x + s • (z - x) ∈ J → J = H
    by_cases he : J = H
    · exact Eventually.of_forall fun _ _ => he
    have hxJ : x ∉ J := fun hxJ => he (huniq J hJ hxJ)
    obtain ⟨a, q, rfl, -⟩ := hJ
    have hcont : ContinuousAt (fun s : ℚ =>
        x (D.datum.root a) + s * (z - x) (D.datum.root a)) 0 := by fun_prop
    have hn : x (D.datum.root a) ≠ q := fun hq => hxJ ⟨hx', hq⟩
    filter_upwards [hcont.eventually_ne (y := q) (by simpa using hn)] with s hs
    intro hm
    exact (hs (by simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      using hm.2)).elim
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hu zero_lt_one)
  refine ⟨s, hs, ?_, ?_⟩
  · obtain ⟨a, q, rfl, -⟩ := hH
    exact ⟨hx'.affine hz' s, by simp [LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, hx.2, hz.2]⟩
  · rintro J hJ ⟨w, hw, hwJ⟩
    rw [segment_eq_image'] at hw
    obtain ⟨b, ⟨hb, hb'⟩, rfl⟩ := hw
    simp only [add_sub_cancel_left, smul_smul] at hwJ
    have hbs := mul_le_of_le_one_left hs.le hb'
    have hn := mul_nonneg hb hs.le
    have hm : x + (b * s) • (z - x) ∈ segment ℚ x z := by
      rw [segment_eq_image']
      exact ⟨_, ⟨hn, hbs.trans (lt_min_iff.mp hs').2.le⟩, rfl⟩
    have hbs' : b * s ∈ Set.Ioo l u :=
      ⟨hl.trans_le hn, hbs.trans_lt (lt_min_iff.mp hs').1⟩
    exact hsub hbs' ⟨J, hJ, _, hm, hwJ⟩ hwJ

/-- The pointwise fixer of the common panel contains both alcove fixers.
Among lifts of Iwahori–Weyl motions it detects pointwise fixation of the wall. -/
theorem exists_panelSubgroup (hC : C.Realizes t) (h₀ : t.Position v₀)
    (hc : t.Regular c) (hy : t.Regular y)
    (hsep : {J | t.IsWall J ∧ Separates J c y} = {H}) :
    ∃ L : Subgroup (rationalPoints C.G), C.alcoveFixer t c ≤ L ∧ C.alcoveFixer t y ≤ L ∧
      ∀ (n : t.iwahoriWeyl v₀) (g : rationalPoints C.G), C.Lifts t n g →
        (g ∈ L ↔ ∀ v ∈ H, n.val v = v) := by
  have hmem : H ∈ {J | t.IsWall J ∧ Separates J c y} := by
    rw [hsep]
    exact Set.mem_singleton H
  obtain ⟨hH, -, -, x, hx, hxH⟩ := hmem
  have hx' := Transport.position_of_wall hH hxH
  have hcy (J) (hJ : t.IsWall J) (hi : (segment ℚ c y ∩ J).Nonempty) : J = H := by
    have h : J ∈ {J | t.IsWall J ∧ Separates J c y} :=
      ⟨hJ, hc.2 J hJ, hy.2 J hJ, hi⟩
    rwa [hsep, Set.mem_singleton_iff] at h
  refine ⟨C.panelFixer t c y H, ?_⟩
  unfold Chart.panelFixer
  refine ⟨le_iInf₂ fun p hp => C.alcoveFixer_le_fixer
    (Transport.position_of_wall hH hp.1) hc hp.2.1,
    le_iInf₂ fun p hp => C.alcoveFixer_le_fixer
      (Transport.position_of_wall hH hp.1) hy hp.2.2, ?_⟩
  intro n g hg
  constructor
  · intro hgL z hz
    have fix (p) (hp : p ∈ H)
        (hxp : ∀ J, t.IsWall J → (segment ℚ x p ∩ J).Nonempty → J = H) : n.val p = p := by
      have hpU : p ∈ H ∧ t.InClosure p c ∧ t.InClosure p y := by
        refine ⟨hp, Transport.incident_of_segments hH hx' hp hc hxp ?_,
          Transport.incident_of_segments hH hx' hp hy hxp ?_⟩
        · rintro J hJ ⟨w, hw, hwJ⟩
          exact hcy J hJ ⟨w, (convex_segment (𝕜 := ℚ) c y).segment_subset hx
            (left_mem_segment ℚ c y) hw, hwJ⟩
        · rintro J hJ ⟨w, hw, hwJ⟩
          exact hcy J hJ ⟨w, (convex_segment (𝕜 := ℚ) c y).segment_subset hx
            (right_mem_segment ℚ c y) hw, hwJ⟩
      exact hg.apply_eq_of_fixes hC h₀ (Transport.position_of_wall hH hp)
        (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hgL p) hpU)
    have huniq (J) (hJ : t.IsWall J) (hxJ : x ∈ J) : J = H := hcy J hJ ⟨x, hx, hxJ⟩
    have hfix := fix x hxH (by
      rintro J hJ ⟨w, hw, hwJ⟩
      rw [segment_same, Set.mem_singleton_iff] at hw
      exact huniq J hJ (hw ▸ hwJ))
    obtain ⟨s, hs, hp, hxp⟩ := hC.small_wall_segment hH hxH hz huniq
    have he := fix _ hp hxp
    rw [Transport.iwahoriWeyl_affine n hx' (Transport.position_of_wall hH hz), hfix,
      add_right_inj, smul_right_inj hs.ne', sub_left_inj] at he
    exact he
  · intro hn
    refine Subgroup.mem_iInf.mpr fun p => Subgroup.mem_iInf.mpr fun hp => ?_
    have h := hg p (Transport.position_of_wall hH hp.1)
    rw [hn p hp.1] at h
    exact Chart.carries_self_iff.mp h

end Chart.Realizes
end Langlands.Endoscopy.Weighted.Facet
