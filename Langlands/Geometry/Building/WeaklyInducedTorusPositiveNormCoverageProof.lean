import Langlands.Geometry.Building.WeaklyInducedTorusPositiveNormCoverageStatement
import Langlands.Geometry.Building.TorusFiltration.PrincipalRootPoints
import Langlands.GroupScheme.Torus.GaloisNormUnit
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity
import Langlands.GroupScheme.AffineWeilRestrictionMaps
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Torus.BaseChange

/-! # Positive-depth norm coverage for weakly induced tori

Proof of `WeaklyInducedTorusPositiveNormCoverageStatement` (Kaletha–Prasad,
Proposition B.6.6): the induced torus is the Weil restriction `Res_{L/K}(T_L)` along
a finite tame extension `L/K` for which `T_L` is induced, and the homomorphism is the
Galois norm `Res_{L/K}(T_L) → T`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => UnramifiedClosure F
local notation "Ω" => SeparableClosure F

private theorem normCoverage_moduleProjective (L : IntermediateField K Ω)
    [FiniteDimensional K L] : Module.Projective K L :=
  Module.Projective.of_free

/-- If the Weil restriction `R = Res_{L/K}(T_L)` along a finite Galois extension of degree
prime to the residue characteristic is induced, then at every positive depth the norm
`R → T` maps the filtration subgroup of `R` onto that of `T`. -/
theorem map_galoisNorm_localTorusFiltration_eq
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp)
    (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
    [IsAffine (baseChanged K L T.toGrp).X.left]
    [LocallyOfFiniteType (baseChanged K L T.toGrp).X.hom]
    (hd : IsUnit (Module.finrank K L : sepClosureIntegers F))
    (hS : IsInducedTorus (AffineWeil.commGroupScheme K L (baseChanged K L T.toGrp)))
    [IsAffine (AffineWeil.commGroupScheme K L (baseChanged K L T.toGrp)).X.left]
    {r : ℝ≥0} (hr : 0 < r) :
    (localTorusFiltration F (AffineWeil.commGroupScheme K L (baseChanged K L T.toGrp))
        hS.isTorus r).map (rationalPoints.map (GaloisNorm.norm K L T)) =
      localTorusFiltration F T hT r := by
  let : Module.Projective K L := normCoverage_moduleProjective F L
  let : Smooth T.X.hom := hT.smooth
  let S := AffineWeil.commGroupScheme K L (baseChanged K L T.toGrp)
  apply le_antisymm
  · exact map_localTorusFiltration_le F S hS.isTorus hT
      (Additive.ofMul (GaloisNorm.norm K L T)) r
  · intro t ht
    have ht' : t ∈ localGeometricCharacterCongruence F T r := by
      change t ∈ localTorusFiltrationAtSplitting F (localTorusSplittingData F T hT).L T r at ht
      rw [localTorusFiltrationAtSplitting, ite_eq_right (ne_of_gt hr)] at ht
      exact ht.2
    obtain ⟨y, hy, hyt⟩ :=
      exists_pow_eq_of_mem_localGeometricCharacterCongruence F T hT hr hd ht'
    refine ⟨rationalPoints.map (AffineWeil.unit K L T.toGrp) y, ?_, ?_⟩
    · have hx := map_extendedCharacterCongruence_le K Ω (algebraicExtensionAddValuation F Ω)
        T.toGrp (AffineWeil.unit K L T.toGrp) r ⟨y, hy, rfl⟩
      let Ls := localTorusSplittingData F S hS.isTorus
      change _ ∈ localTorusFiltrationAtSplitting F Ls.L S r
      rw [localTorusFiltrationAtSplitting_eq_geometric_of_induced F Ls.L S Ls.splits hS hr]
      exact hx
    · rw [← hyt, ← GaloisNorm.unit_norm_rationalPoints]
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

end Langlands.Geometry.Building

namespace Langlands.Geometry.Building

/-- **Kaletha–Prasad, Proposition B.6.6.** For a weakly induced torus `T` over `K = F^ur` and every
positive depth `r`, the norm from the Weil restriction `Res_{L/K}(T_L)` along a finite tame
extension `L/K` for which `T_L` is induced maps the depth-`r` subgroup of `Res_{L/K}(T_L)` onto
the depth-`r` subgroup of `T`. -/
theorem weaklyInducedTorusPositiveNormCoverage :
    WeaklyInducedTorusPositiveNormCoverageStatement.{u} := by
  intro F _ _ _ _ T hT hW r hr
  obtain ⟨L, hfin, htame, hind⟩ := hW
  let : IsAffine T.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  let : FiniteDimensional (UnramifiedClosure F) L := hfin
  let : IsGalois (UnramifiedClosure F) L := isGalois_of_isTamelyRamified F L htame
  let : Module.Projective (UnramifiedClosure F) L := normCoverage_moduleProjective F L
  have hTL : IsTorus (baseChanged (UnramifiedClosure F) L T.toGrp) := IsTorus.baseChange hT
  let : IsAffine (baseChanged (UnramifiedClosure F) L T.toGrp).X.left :=
    SplittingAssembly.isAffine_of_isTorus _ hTL
  let : Smooth (baseChanged (UnramifiedClosure F) L T.toGrp).X.hom := hTL.smooth
  have hS : IsInducedTorus
      (AffineWeil.commGroupScheme (UnramifiedClosure F) L
        (baseChanged (UnramifiedClosure F) L T.toGrp)) :=
    AffineWeil.isInducedTorus_commGroupScheme_of_isInduced (UnramifiedClosure F) L T hind
  let : IsAffine (AffineWeil.commGroupScheme (UnramifiedClosure F) L
      (baseChanged (UnramifiedClosure F) L T.toGrp)).X.left :=
    SplittingAssembly.isAffine_of_isTorus _ hS.isTorus
  have hd : IsUnit (Module.finrank (UnramifiedClosure F) L : sepClosureIntegers F) :=
    isUnit_natCast_sepClosureIntegers F (not_dvd_finrank_of_tame F L htame)
  refine ⟨AffineWeil.commGroupScheme (UnramifiedClosure F) L
    (baseChanged (UnramifiedClosure F) L T.toGrp), hS,
    Additive.ofMul (GaloisNorm.norm (UnramifiedClosure F) L T), ?_⟩
  exact map_galoisNorm_localTorusFiltration_eq F T hT L hd hS hr

end Langlands.Geometry.Building
