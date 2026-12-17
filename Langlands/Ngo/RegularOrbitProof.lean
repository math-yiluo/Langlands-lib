import Langlands.Ngo.KostantSpecialization
import Langlands.Ngo.RegularOrbitBorel
import Langlands.Ngo.PrincipalGradingProof

/-! # The regular open is the image of the smooth orbit map of the Kostant section -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

open KostantDilation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 6144

/-- Every point with centralizer of dimension equal to the rank lies in the
orbit of the section. This also shows that the dimension locus is open. -/
theorem lieRegularSet_subset_range_sectionOrbit {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
    {b : SchemeAction G (vectorScheme G)} {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    (hc : GoodCharacteristic k p.base) (hb : RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (hs : Smooth (sectionOrbit b ε).left) :
    lieRegularSet p b ⊆ Set.range (sectionOrbit b ε).left := by
  have := p.isConnectedReductive.smooth
  intro z hz
  obtain ⟨K, _, _, _, ξ, rfl⟩ := BorelCoverage.exists_geometric_point_over (X := vectorScheme G) z
  obtain ⟨x, rfl⟩ := (vectorPoints G K).surjective ξ
  obtain ⟨g, hg⟩ := exists_adjoint_mem_nonpos p hc b hb x
  apply (act_image_iff hb hχ hε hs g x).mp
  apply nonpos_image principalGrading hc hb hχ hε hs hg
  rw [← hb]
  exact (dim_stab_act b g (vectorPoints G K x) (IsLocalRing.closedPoint K)).trans hz

/-- The characteristic map on regular elements is smooth, and the section
orbit gives a smooth surjection onto the regular open. -/
theorem regularOrbit : RegularOrbitStatement.{u} := by
  intro k _ G _ p hc b hb χ hχ ε hε
  have hs := smooth_sectionOrbit principalGrading hc hb hε
  apply regularOrbit_of_range hb hχ hε hs
  exact Set.Subset.antisymm (range_sectionOrbit_subset hb hχ hε hs)
    ((lieRegular_subset p b).trans (lieRegularSet_subset_range_sectionOrbit hc hb hχ hε hs))

end Langlands.Ngo
