import Langlands.Geometry.Building.AffineWeylFacetFixing
import Langlands.Geometry.Building.KPDegenerateCosetDeeperLatticeProof
import Langlands.Geometry.Building.KPOptimalPointDominationProof
import Langlands.Geometry.Building.KPOptimalPointExistenceProof

/-! # A degenerate Lie coset lies in a deeper lattice at an optimal point -/

universe u

namespace Langlands.Geometry.Building

open ParahoricBuildingData.LieFiltrationData

/-- The optimal-point containment in Kaletha–Prasad, Proposition 13.6.7,
for nonempty affine roots. -/
theorem degenerateLieCosetInOptimalLattice : DegenerateLieCosetInOptimalLatticeStatement.{u} := by
  intro F _ _ _ _ G _ P hP hne L hL hper x r hfg X hX hdeg
  obtain ⟨y, s, hrs, hcoset⟩ :=
    degenerateLieCosetInDeeperLattice F G P hP L hL hper x r hfg X hX hdeg
  obtain ⟨g, z, rfl⟩ := P.exists_smul_apartmentMap y
  let B := P.toValuationBuildingData
  have hRoots := B.isAffineRootSystemWithRankZero_affineRoots
  obtain ⟨c, hc, hzc⟩ := hRoots.isLocallyFiniteReflectionArrangement.exists_regularPoint_closure z
  let choosePoint : AffineRootSystem.OptimalPointChoice P.affineRoots c := fun S =>
    let h := AffineRootSystem.optimalPointExistence _ _ P.affineRoots hRoots
      ⟨2, B.two_mem_rationalRootPeriods_affineRoots⟩ c hc S.val S.property.1 S.property.2
    ⟨h.choose, h.choose_spec⟩
  obtain ⟨S, hle⟩ := apartmentOptimalPointDomination F G P L c hc hne choosePoint z hzc s
  have hleBuilding : lieFiltrationOnBuilding hL (g • P.apartmentMap z) s ≤
      lieFiltrationOnBuilding hL (g • P.apartmentMap (choosePoint S).val) s := by
    simp only [lieFiltrationOnBuilding_smul_apartmentMap]
    exact Submodule.map_mono hle
  exact ⟨g • P.apartmentMap (choosePoint S).val, s,
    ⟨g, (choosePoint S).val, rfl, c, S.val, (choosePoint S).property⟩, hrs,
    fun Y hY => hleBuilding (hcoset Y hY)⟩

end Langlands.Geometry.Building
