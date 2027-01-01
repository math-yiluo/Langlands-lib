import Langlands.Endoscopy.Weighted.FacetHeckeLength

/-! # Exiting an alcove through one separating wall -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Transport

open Nonstandard Filter _root_.Topology

universe i x y r
variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {c v p q z : ToralPoint D ℚ} {H J : Set (ToralPoint D ℚ)}

/-- Walls met by the closed segment, including those at its endpoints. -/
def metWalls (t : Transport R k) (c v : ToralPoint D ℚ) : Set (Set (ToralPoint D ℚ)) :=
  {H | t.IsWall H ∧ (segment ℚ c v ∩ H).Nonempty}

theorem metWalls_eq_crossingWalls (hc : t.Regular c) (hv : t.Regular v) :
    t.metWalls c v = t.crossingWalls c v := by
  ext H
  exact ⟨fun h => ⟨h.1, hc.2 _ h.1, hv.2 _ h.1, h.2⟩, fun h => ⟨h.1, h.2.2.2⟩⟩

theorem metWalls_sub (hp : p ∈ segment ℚ c v) : t.metWalls c p ⊆ t.metWalls c v := by
  rintro H ⟨hH, u, hu, hu'⟩
  exact ⟨hH, u, (convex_segment (𝕜 := ℚ) c v).segment_subset (left_mem_segment ℚ c v) hp hu, hu'⟩

theorem metWalls_triangle (hc : t.Position c) (hv : t.Position v) (hp : t.Position p) :
    t.metWalls c p ⊆ t.metWalls c v ∪ t.metWalls v p := by
  rintro H ⟨hH, hu⟩
  obtain ⟨a, b, rfl, _⟩ := id hH
  rw [segment_inter_rootLevel_iff hc hp] at hu
  simp only [Set.mem_union, metWalls, Set.mem_ofPred_eq, hH, true_and,
    segment_inter_rootLevel_iff hc hv, segment_inter_rootLevel_iff hv hp]
  grind

private theorem wall_pos (hH : t.IsWall H) (hv : v ∈ H) : t.Position v := by
  obtain ⟨a, b, rfl, _⟩ := hH
  exact hv.1

private theorem wall_line (hH : t.IsWall H) (hv : v ∈ H) (hu : p ∈ H) (s : ℚ) :
    v + s • (p - v) ∈ H := by
  obtain ⟨a, b, rfl, _⟩ := hH
  exact ⟨hv.1.affine hu.1 s, by simp only [LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, hv.2, hu.2, sub_self, smul_zero, add_zero]⟩

private theorem incident_of_met (hc : t.Regular c) (hv : v ∈ H) (hp : p ∈ segment ℚ c v)
    (hh : H ∈ t.metWalls c p) : p = v := by
  obtain ⟨hH, hu⟩ := hh
  have he := hc.2 _ hH
  obtain ⟨a, b, rfl, _⟩ := hH
  have hn : c (D.datum.root a) ≠ b := fun h => he ⟨hc.1, h⟩
  rw [segment_inter_rootLevel_iff hc.1 (hc.1.segment hv.1 hp)] at hu
  rw [segment_eq_image'] at hp
  obtain ⟨s, ⟨hs, hs'⟩, rfl⟩ := hp
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hv.2] at hu
  have h : s = 1 := by
    by_contra hne
    have hlt := lt_of_le_of_ne hs' hne
    rcases lt_or_gt_of_ne hn with h | h
    · have h₁ := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h)
      rcases hu with h' | h' <;> linarith
    · have h₁ := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h)
      rcases hu with h' | h' <;> linarith
  simp [h]

variable (hfin : ∀ x y, t.Position x → t.Position y → (t.metWalls x y).Finite)

include hfin in
private theorem short_move (hc : t.Position c) (hv : t.Position v) (hp : t.Position p) :
    ∃ s : ℚ, 0 < s ∧ t.metWalls c (v + s • (p - v)) ⊆ t.metWalls c v := by
  have hs : ∀ᶠ s : ℚ in 𝓝[>] 0, ∀ H ∈ t.metWalls v p,
      H ∈ t.metWalls v (v + s • (p - v)) → v ∈ H := by
    apply (eventually_all_finite (hfin v p hv hp)).mpr
    rintro H ⟨hH, _⟩
    obtain ⟨a, b, rfl, _⟩ := hH
    let f := fun s : ℚ => v (D.datum.root a) + s * (p (D.datum.root a) - v (D.datum.root a))
    have h : Tendsto f (𝓝[>] 0) (𝓝 (v (D.datum.root a))) := by
      have h₀ : Continuous f := by unfold f; fun_prop
      simpa [f] using (h₀.continuousWithinAt (x := 0) (s := Set.Ioi (0 : ℚ))).tendsto
    rcases lt_trichotomy (v (D.datum.root a)) b with h₁ | h₁ | h₁
    · filter_upwards [h.eventually_lt_const h₁] with s hs
      rintro ⟨_, hw⟩
      rw [segment_inter_rootLevel_iff hv (hv.affine hp s)] at hw
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul] at hw
      unfold f at hs
      rcases hw with hw | hw <;> exfalso <;> linarith
    · exact Eventually.of_forall fun _ _ => ⟨hv, h₁⟩
    · filter_upwards [h.eventually_const_lt h₁] with s hs
      rintro ⟨_, hw⟩
      rw [segment_inter_rootLevel_iff hv (hv.affine hp s)] at hw
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul] at hw
      unfold f at hs
      rcases hw with hw | hw <;> exfalso <;> linarith
  have ht : ∀ᶠ s : ℚ in 𝓝[>] 0, 0 < s ∧ s < 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨s, hs', hs₀, hs₁⟩ := (hs.and ht).exists
  refine ⟨s, hs₀, fun J hJ => ?_⟩
  rcases metWalls_triangle hc hv (hv.affine hp s) hJ with h | h
  · exact h
  · have hm : v + s • (p - v) ∈ segment ℚ v p := by
      rw [segment_eq_image']
      exact ⟨s, ⟨hs₀.le, hs₁.le⟩, rfl⟩
    exact ⟨h.1, v, right_mem_segment ℚ c v, hs' J (metWalls_sub hm h) h⟩

include hfin in
private theorem avoid_second_wall (hc : t.Regular c) (hH : t.IsWall H) (hv : v ∈ H)
    (hJ : t.IsWall J) (hv' : v ∈ J) (hp : p ∈ H) (hp' : p ∉ J) :
    ∃ u, t.Position u ∧ H ∈ t.metWalls c u ∧ J ∉ t.metWalls c u ∧
      t.metWalls c u ⊆ t.metWalls c v := by
  have hn := hc.2 J hJ
  obtain ⟨a, b, rfl, _⟩ := hJ
  have hc' : c (D.datum.root a) ≠ b := fun he => hn ⟨hc.1, he⟩
  have hne : p (D.datum.root a) - b ≠ 0 := sub_ne_zero.mpr (fun he => hp' ⟨wall_pos hH hp, he⟩)
  let d := (c (D.datum.root a) - b) / (p (D.datum.root a) - b)
  let u := v + d • (p - v)
  have hu : u ∈ H := wall_line hH hv hp d
  have hue : u (D.datum.root a) = c (D.datum.root a) := by
    simp only [u, d, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      hv'.2, div_mul_cancel₀ _ hne, add_sub_cancel]
  obtain ⟨s, hs, hsub⟩ := short_move hfin hc.1 hv'.1 (wall_pos hH hu)
  have hw := hv'.1.affine (wall_pos hH hu) s
  refine ⟨_, hw, ⟨hH, _, right_mem_segment ℚ _ _, wall_line hH hv hu s⟩, ?_, hsub⟩
  rintro ⟨_, h⟩
  rw [segment_inter_rootLevel_iff hc.1 hw] at h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    hue, hv'.2] at h
  rcases lt_or_gt_of_ne hc' with hlt | hgt
  · have := mul_neg_of_pos_of_neg hs (sub_neg.mpr hlt)
    rcases h with h | h <;> linarith
  · have := mul_pos hs (sub_pos.mpr hgt)
    rcases h with h | h <;> linarith

include hfin in
private theorem first_wall (hc : t.Regular c) (hp : t.Position p) (hne : (t.metWalls c p).Nonempty) :
    ∃ H ∈ t.metWalls c p, ∃ v ∈ H, t.metWalls c v = {H} := by
  classical
  let P := fun n : ℕ => ∃ z, t.Position z ∧ (t.metWalls c z).Nonempty ∧
    t.metWalls c z ⊆ t.metWalls c p ∧ (t.metWalls c z).ncard = n
  have hex : ∃ n, P n := ⟨_, p, hp, hne, Set.Subset.rfl, rfl⟩
  obtain ⟨z, hz, hs, hsub, hn⟩ := Nat.find_spec hex
  have hmin (u) (hu : t.Position u) (hm : (t.metWalls c u).Nonempty)
      (hle : t.metWalls c u ⊆ t.metWalls c z) : t.metWalls c u = t.metWalls c z := by
    apply Set.eq_of_subset_of_ncard_le hle _ (hfin c z hc.1 hz)
    rw [hn]
    exact Nat.find_min' hex ⟨u, hu, hm, hle.trans hsub, rfl⟩
  have hinc (H J) (hH : H ∈ t.metWalls c z) (hJ : J ∈ t.metWalls c z) : H ⊆ J := by
    obtain ⟨v, hv, hvH⟩ := hH.2
    have hvp := hc.1.segment hz hv
    have hvmin := hmin v hvp ⟨H, hH.1, v, right_mem_segment ℚ _ _, hvH⟩ (metWalls_sub hv)
    have hJ' : J ∈ t.metWalls c v := hvmin.symm ▸ hJ
    obtain ⟨x, hx, hxJ⟩ := hJ'.2
    have hxmin := hmin x (hc.1.segment hvp hx) ⟨J, hJ.1, x, right_mem_segment ℚ _ _, hxJ⟩
      ((metWalls_sub hx).trans (metWalls_sub hv))
    have hvJ : v ∈ J := incident_of_met hc hvH hx (hxmin.symm ▸ hH) ▸ hxJ
    intro y hy
    by_contra hnot
    obtain ⟨u, hu, huH, huJ, hu'⟩ := avoid_second_wall hfin hc hH.1 hvH hJ.1 hvJ hy hnot
    exact huJ ((hmin u hu ⟨H, huH⟩ (hu'.trans (metWalls_sub hv))).symm ▸ hJ)
  obtain ⟨H, hH⟩ := hs
  obtain ⟨v, hv, hvH⟩ := hH.2
  refine ⟨H, hsub hH, v, hvH, ?_⟩
  rw [hmin v (hc.1.segment hz hv) ⟨H, hH.1, v, right_mem_segment ℚ _ _, hvH⟩ (metWalls_sub hv)]
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨hH, fun J hJ =>
    Set.Subset.antisymm (hinc J H hJ hH) (hinc H J hH hJ)⟩

include hfin in
/-- Some wall separating two regular positions can be crossed first, without
meeting any other wall. -/
theorem exists_adjacent (hc : t.Regular c) (hp : t.Regular p)
    (hne : (t.crossingWalls c p).Nonempty) :
    ∃ H ∈ t.crossingWalls c p, ∃ y, t.Regular y ∧ t.crossingWalls c y = {H} := by
  rw [← metWalls_eq_crossingWalls hc hp] at hne ⊢
  obtain ⟨H, hH, v, hv, he⟩ := first_wall hfin hc hp.1 hne
  have hvp := wall_pos hH.1 hv
  have hq := hvp.affine hc.1 (-1)
  obtain ⟨s, hs, hsub⟩ := short_move hfin hc.1 hvp hq
  let y := v + s • ((v + (-1 : ℚ) • (c - v)) - v)
  have hy : t.Position y := hvp.affine hq s
  have hsep : Separates H c y := by
    have hn := hc.2 _ hH.1
    obtain ⟨a, b, e, _⟩ := hH.1
    subst H
    have hc' : c (D.datum.root a) ≠ b := fun e => hn ⟨hc.1, e⟩
    rw [separates_rootLevel_iff hc.1 hy]
    simp only [y, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hv.2]
    rcases lt_or_gt_of_ne hc' with hlt | hgt
    · exact Or.inl ⟨hlt, by linarith [mul_neg_of_pos_of_neg hs (sub_neg.mpr hlt)]⟩
    · exact Or.inr ⟨by linarith [mul_pos hs (sub_pos.mpr hgt)], hgt⟩
  have hle : t.metWalls c y ⊆ {H} := hsub.trans he.subset
  have hyr : t.Regular y := by
    refine ⟨hy, fun J hJ hyJ => ?_⟩
    have h : J = H := hle ⟨hJ, y, right_mem_segment ℚ _ _, hyJ⟩
    exact hsep.2.1 (h ▸ hyJ)
  refine ⟨H, hH, y, hyr, ?_⟩
  rw [← metWalls_eq_crossingWalls hc hyr]
  exact Set.Subset.antisymm hle (Set.singleton_subset_iff.mpr ⟨hH.1, hsep.2.2⟩)

end Langlands.Endoscopy.Weighted.Facet.Transport
