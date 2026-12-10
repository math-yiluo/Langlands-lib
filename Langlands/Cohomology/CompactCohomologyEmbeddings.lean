import Langlands.Cohomology.CompactNeighborhoodCohomology
import Langlands.Cohomology.IntervalResolution
import Langlands.Cohomology.OpenRestrictionCohomology
import Langlands.Cohomology.TopologicalCohomologyClosedEmbedding

/-! # Neighborhood cohomology under closed direct image and open restriction -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace Topology

universe u

namespace Langlands.Cohomology.OpenMayerVietoris

variable {X Y : TopCat.{u}} {R : Type u} [CommRing R] {F : TopCat.Sheaf (ModuleCat.{u} R) X}
  (I : InjectiveResolution F)

local instance (f : X ⟶ Y) : (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).Additive where
  map_add {_ _ _ _} := rfl

/-- Direct image along a closed embedding preserves injective resolutions. -/
abbrev closedImageResolution (f : X ⟶ Y) (hf : IsInducing f) (hc : IsClosed (range f)) :
    InjectiveResolution ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj F) :=
  letI := TopologicalDerivedSections.pushforward_preservesHomology_of_closedImage R f hf hc
  DerivedComparison.mapInjectiveResolution (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f) I

/-- Vanishing after shrinking around an ambient set passes to its preimage
under a closed embedding. -/
theorem cohomologyVanishesNear_preimage_of_closedImage
    (f : X ⟶ Y) (hf : IsInducing f) (hc : IsClosed (range f)) (q : ℕ) {L : Set Y}
    (h : CohomologyVanishesNear (closedImageResolution I f hf hc) q L) :
    CohomologyVanishesNear I q (f ⁻¹' L) := by
  intro U hU c
  obtain ⟨O, hO, hpre⟩ := hf.isOpen_iff.mp U.isOpen
  let V : Opens Y := ⟨O ∪ (range f)ᶜ, hO.union hc.isOpen_compl⟩
  have hVU : (Opens.map f).obj V = U := by
    ext x
    change (f x ∈ O ∨ f x ∉ range f) ↔ x ∈ (U : Set X)
    rw [← hpre]
    exact or_iff_left (by exact fun hn => hn (mem_range_self x))
  subst U
  have hLV : L ⊆ (V : Set Y) := by
    intro y hy
    by_cases hyr : y ∈ range f
    · obtain ⟨x, rfl⟩ := hyr
      exact hU hy
    · exact Or.inr hyr
  obtain ⟨W, hWV, hLW, hz⟩ := h V hLV c
  exact ⟨(Opens.map f).obj W, (Opens.map f).monotone hWV, preimage_mono hLW, hz⟩

/-- Vanishing after shrinking on an open subspace passes to the same set
viewed in the whole space. -/
theorem cohomologyVanishesNear_of_openRestriction (G : Opens X) (q : ℕ) {K : Set X}
    (hKG : K ⊆ (G : Set X))
    (h : CohomologyVanishesNear (OpenRestriction.restrictResolution R I G) q
      (Subtype.val ⁻¹' K : Set G)) :
    CohomologyVanishesNear I q K := by
  intro U hKU c
  let j := Opens.inclusion' G
  let V : Opens G := (Opens.map j).obj U
  let image := (Opens.isOpenEmbedding G).functor
  have hVU : image.obj V ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hKV : (Subtype.val ⁻¹' K : Set G) ⊆ (V : Set G) := fun _ hx => hKU hx
  let cV : H (OpenRestriction.restrictResolution R I G) q V := res I q hVU c
  obtain ⟨W, hWV, hKW, hz⟩ := h V hKV cV
  have hWV' : image.obj W ≤ image.obj V := image.monotone hWV
  have hr : resC I hWV' = resC (OpenRestriction.restrictResolution R I G) hWV := by
    ext n x
    simp only [resC_f_apply]
    change (I.cocomplex.X n).obj.map (homOfLE hWV').op x =
      (I.cocomplex.X n).obj.map (image.map (homOfLE hWV)).op x
    rw [show image.map (homOfLE hWV) = homOfLE hWV' from Subsingleton.elim _ _]
  refine ⟨image.obj W, hWV'.trans hVU, fun x hx => ⟨⟨x, hKG hx⟩, hKW hx, rfl⟩, ?_⟩
  rw [← res_comp_apply I q hVU hWV']
  change HomologicalComplex.homologyMap (resC I hWV') q cV = 0
  rw [hr]
  exact hz

end Langlands.Cohomology.OpenMayerVietoris
