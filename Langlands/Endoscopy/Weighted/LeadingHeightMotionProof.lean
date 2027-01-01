import Langlands.Endoscopy.Weighted.FacetRechartPosition
import Langlands.Endoscopy.Weighted.FacetAcrossProof
import Langlands.Endoscopy.Weighted.FacetSubsystemBoundsProof

/-! # Common Levi height differences after centralizer motion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie
open LeadingMotion

universe i x y r u u' b
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

/-- Choose reference elements of the original subsystem once, then factor
each pair of translated representatives with common height differences. -/
theorem leadingHeightMotion : LeadingHeightMotionStatement.{i,x,y,r,u,u',b} := by
  intro D R S T k _ _ N hp hr F _ _ _ _ L _ _ _ _ A B P A' B' Q C E U W t hW hW' ht ht'
    M M' h i j hi hj g g' hg s hs hs' _ _ hmax _ H H' l u hu a a' ha ha' _ _ _ _
    V _ _ _ e he v w d hv hw n n' hn hn'
  -- The two fields induce the same pair of subsystem transports.
  obtain ⟨q, hq, hM⟩ := subsystemTransportStatement ht hi
  obtain ⟨q₁, hq₁, hM'⟩ := subsystemTransportStatement ht' hj
  obtain ⟨q', hq', hG⟩ := subsystemTransportStatement hs (hi.rechart g)
  obtain ⟨q₂, hq₂, hG'⟩ := subsystemTransportStatement hs' (hj.rechart g')
  obtain rfl := hq.unique hq₁
  obtain rfl := hq'.unique hq₂
  obtain ⟨f⟩ := coordinatesStatement hM
  obtain ⟨b⟩ := coordinatesStatement hM'
  obtain ⟨f'⟩ := coordinatesStatement hG
  obtain ⟨b'⟩ := coordinatesStatement hG'
  have hmove := facetAcross hp hr W q (hW.restrict hi) (hW'.restrict hj) hM hM'
    _ _ _ (Chart.Restricts.refl M) (Chart.Restricts.refl M') g g' hg q'
  rw [show g ≫ (show M.G ⟶ M.G from 𝟙 M.G).hom.hom = g from Category.comp_id g,
    show g' ≫ (show M'.G ⟶ M'.G from 𝟙 M'.G).hom.hom = g' from Category.comp_id g'] at hmove
  -- Descend in the first field, then compare at the same source and target.
  have hpair (y : ToralPoint D ℚ) (hy : s.Admissible y d) :
      ∃ z, t.Admissible z d ∧ ∃ p p', M.CarriesTo g z y p ∧ M'.CarriesTo g' z y p' := by
    have hy' : q'.Admissible y d := ⟨hq'.position hy.1, hy.2⟩
    obtain ⟨z, hz, hm⟩ := ambient_source hp hr ht hi (hW.restrict hi) hq hM hmax hg.1 hG hv hy'
    have hz' : q.Admissible z d := ⟨hq.position hz.1, hz.2⟩
    obtain ⟨_, p, p', h₁, h₂, _⟩ := hmove hG hG' f b f' b' z y d hz' hy' hm
    exact ⟨z, hz, p, p', h₁, h₂⟩
  obtain ⟨z₀, _, p₀, p₀', h₀, h₀'⟩ := hpair w hw
  refine ⟨p₀, p₀', ?_⟩
  intro w' hw' m m' hm hm'
  obtain ⟨z, hz, hrz, hχz⟩ := liftPosition hp hr hs hu hw hw'
  have h₁ := LeadingMotion.extend facetCrossExtension hp hr (hW.rechart _) hs ha hw.1 hz.1
    (carries_lift hs ha hm hrz hχz)
  have h₂ := LeadingMotion.extend facetCrossExtension hp hr (hW'.rechart _) hs' ha' hw.1 hz.1
    (carries_lift hs' ha' hm' hrz hχz)
  obtain ⟨v', hv', p, p', hm₁, hm₂⟩ := hpair z hz
  refine ⟨v', displacement t e S ((z - v') - (w - z₀)), displacement t e R (v' - v), hv', ?_, ?_⟩
  · exact factor facetCrossExtension hp hr hW ht hi hg.1 hs he hv'.1 hz.1 h₀ hm₁
      ((hn.left_iff _).mpr h₁)
  · exact factor facetCrossExtension hp hr hW' ht' hj hg.2.1 hs' he hv'.1 hz.1 h₀' hm₂
      ((hn'.left_iff _).mpr h₂)

end Langlands.Endoscopy.Weighted.Facet
