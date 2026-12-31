import Langlands.Endoscopy.Weighted.FacetAlcoveIndex
import Langlands.Endoscopy.Weighted.FacetWildFixers
import Langlands.Endoscopy.Weighted.FacetIwahoriMotion

/-! # A position whose full fixer equals the pointwise alcove fixer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Filter
open scoped CategoryTheory.MonObj _root_.Topology

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000

variable {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {c v w z : ToralPoint D ℚ} {e : ℕ}

/-- Pairs of coordinate blocks whose shifted valuation grids coincide.
`none` stands for the toral block, and `some a` for the root `a`. -/
def gridTies (R : Set D.I) (e : ℕ) (v : ToralPoint D ℚ) : Set (Option R × Option R) :=
  {p | OnGrid e (coordShift v p.1 - coordShift v p.2)}

namespace Wild

theorem Near.gridTies_subset (h : Near R e v w) : gridTies R e w ⊆ gridTies R e v := by
  rintro ⟨a, b⟩ hab
  have hh := h a b _ hab
  change OnGrid e (coordShift v a - coordShift v b)
  rwa [le_antisymm (hh.2 le_rfl) (hh.1 le_rfl)]

/-- At equal numbers of ties the weak incidence of grids is symmetric. -/
theorem Near.reverse_of_ncard_le (h : Near R e v w)
    (hcard : (gridTies R e v).ncard ≤ (gridTies R e w).ncard) : Near R e w v := by
  have heq := Set.eq_of_subset_of_ncard_le h.gridTies_subset hcard (Set.toFinite _)
  intro a b q hq
  have hh := h a b q hq
  by_cases hv : coordShift v a - coordShift v b = q
  · have hw : (a,b) ∈ gridTies R e w := by
      rw [heq]
      change OnGrid e (coordShift v a - coordShift v b)
      rwa [hv]
    have hw' := h a b _ hw
    rw [← le_antisymm (hw'.2 le_rfl) (hw'.1 le_rfl)]
    exact ⟨id, id⟩
  · grind

open private cutClosure_near from Langlands.Endoscopy.Weighted.FacetNearbyProof

private theorem near_ray (R : Set D.I) (he : 0 < e) (v z : ToralPoint D ℚ) :
    ∀ᶠ s in 𝓝 (0 : ℚ), Near R e v (v + s • z) := by
  unfold Near
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  filter_upwards [cutClosure_near he (coordShift v a - coordShift v b)
    (coordShift z a - coordShift z b)] with s hs
  have h (j : Option R) : coordShift (v + s • z) j = coordShift v j + s * coordShift z j := by
    cases j <;> simp [coordShift]
  rw [h, h]
  convert hs using 1
  ring

end Wild

namespace Transport

/-- An alcove contains a position with the fewest pairs of coincident grids. -/
theorem Regular.exists_min_gridTies (hc : t.Regular c) (e : ℕ) :
    ∃ v, t.Position v ∧ t.SameAlcove c v ∧ ∀ w, t.Position w → t.SameAlcove c w →
      (gridTies R e v).ncard ≤ (gridTies R e w).ncard := by
  let U := gridTies R e '' {v | t.Position v ∧ t.SameAlcove c v}
  have hU : U.Nonempty := ⟨_, c, ⟨hc.1, hc.sameAlcove⟩, rfl⟩
  obtain ⟨_, ⟨v, ⟨hv, hcv⟩, rfl⟩, h⟩ := Set.exists_min_image U Set.ncard (Set.toFinite _) hU
  exact ⟨v, hv, hcv, fun w hw hcw => h _ ⟨w, ⟨hw, hcw⟩, rfl⟩⟩

end Transport

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {W : Words I} {N : ℕ}

namespace Chart.Realizes

private theorem near_before (ht : C.Realizes t) (he : 0 < e) (hv : t.Regular v)
    (hz : t.Position z) : ∃ s : ℚ, 0 < s ∧ t.Position (v + s • (v - z)) ∧
      t.SameAlcove v (v + s • (v - z)) ∧ Wild.Near R e v (v + s • (v - z)) := by
  have hpos : t.Position (v + (v - z)) := by simpa using hv.1.affine hz (-1)
  obtain ⟨b, hb, -, -, hsame⟩ := ht.small_segment hv hpos
  rw [add_sub_cancel_left] at hsame
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (Wild.near_ray R he v (v - z))
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hu hb)
  obtain ⟨hsu, hsb⟩ := lt_min_iff.mp hs'
  have hmem : v + s • (v - z) ∈ segment ℚ v (v + b • (v - z)) := by
    rw [segment_eq_image']
    refine ⟨s / b, ⟨(div_pos hs hb).le, (div_le_one hb).mpr hsb.le⟩, ?_⟩
    simp only [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hb.ne']
  refine ⟨s, hs, ?_, ?_, hsub ⟨hl.trans hs, hsu⟩⟩
  · simpa only [add_sub_cancel_left] using hv.1.affine hpos s
  · rintro H hH ⟨x, hx, hxH⟩
    exact hsame H hH ⟨x, (convex_segment _ _).segment_subset (left_mem_segment ℚ _ _) hmem hx, hxH⟩

/-- A point minimizing grid ties in its alcove has no extra symmetries in
its full fixer. The grid must contain the rational coordinate valuations. -/
theorem fixer_eq_alcoveFixer_of_min_gridTies (ht : C.Realizes t)
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) {f : C.Coordinates} (he : 0 < e) (hf : f.Gridded e)
    (hc : t.Regular c) (hv : t.Position v) (hcv : t.SameAlcove c v)
    (hmin : ∀ w, t.Position w → t.SameAlcove c w →
      (gridTies R e v).ncard ≤ (gridTies R e w).ncard) :
    C.fixer v = C.alcoveFixer t c := by
  refine le_antisymm ?_ (fun _ hg => mem_alcoveFixer_iff.mp hg v hv hcv)
  intro g hg
  refine mem_alcoveFixer_iff.mpr fun z hz hcz => ?_
  obtain ⟨s, hs, hp, hvp, hn⟩ := ht.near_before he (hcv.regular hv) hz
  have hn' := hn.reverse_of_ncard_le (hmin _ hp (hcv.trans hvp hc.1 hv hp))
  have hgp := Wild.fixes_original hN hD hw ht hp he hf hn' hg
  have h := ht.fixer_relIndex_bound Iwahori.fixerStepBound hN hD hw f hp hv hz
    (Iwahori.mem_openSegment_before v z hs)
  rw [AddSubgroup.relIndex_eq_one.mpr
    (ht.lattice_zero_le_of_sameAlcove f hv hz (hcv.symm.trans hcz hv hc.1 hz))] at h
  have hne : (C.fixer z).relIndex (C.fixer v ⊓ C.fixer (v + s • (v - z))) ≠ 0 :=
    mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left) (ht.fixer_relIndex_ne_zero hN hD hw hv hz)
  exact Subgroup.relIndex_eq_one.mp (le_antisymm h (Nat.pos_of_ne_zero hne)) ⟨hg, hgp⟩

/-- Every regular alcove admits a point whose full fixer is the pointwise
fixer of that alcove. -/
theorem exists_fixer_eq_alcoveFixer (ht : C.Realizes t)
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) (hc : t.Regular c) :
    ∃ v, t.Position v ∧ t.SameAlcove c v ∧ C.fixer v = C.alcoveFixer t c := by
  obtain ⟨e, he, -, -, hf, -⟩ := ht.common_grid ht ht.coordinates ht.coordinates
  obtain ⟨v, hv, hcv, hmin⟩ := hc.exists_min_gridTies e
  exact ⟨v, hv, hcv, ht.fixer_eq_alcoveFixer_of_min_gridTies hN hD hw he hf hc hv hcv hmin⟩

end Chart.Realizes
end Langlands.Endoscopy.Weighted.Facet
