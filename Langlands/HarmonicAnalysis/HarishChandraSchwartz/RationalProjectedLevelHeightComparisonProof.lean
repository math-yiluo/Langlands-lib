import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalProjectedLevelHeightComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCompactComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalTemperedInduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CompactHeightEnvelope

/-! # Transport of the projected cuspidal level along a change of height -/

universe u

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme

namespace Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {ν : cocharacterLattice S} {s : T.toGrp ⟶ G}
  {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N M : ℕ} [Nonempty (Fin N)] [Nonempty (Fin M)]
  (ρ : MatrixRepresentation G (Fin N)) (τ : MatrixRepresentation G (Fin M))

private theorem nu_finite_of_closedHeight (hρ : IsClosedSubgroup ρ)
    {f : rationalPoints G → ℂ}
    (hf : ∀ r : ℝ, nu (rationalXi hK hPK) (rationalHeight (F := F) ρ) r f < ⊤) :
    ∀ r : ℝ, nu (rationalXi hK hPK) (rationalHeight (F := F) τ) r f < ⊤ := by
  obtain ⟨c, hc⟩ := exists_one_add_rationalHeight_le ρ hρ τ
  exact all_nu_lt_top_of_one_add_height_le_mul (rationalXi_pos K.isOpen hK hPK)
    (rationalHeight_nonneg ρ) (rationalHeight_nonneg τ) (le_max_right c 0)
    (fun x => (hc x).trans (mul_le_mul_of_nonneg_right (le_max_left c 0)
      (by linarith [rationalHeight_nonneg (F := F) ρ x]))) hf

private theorem projectedLevel_height_preserved (H : Subgroup (rationalPoints G))
    (f : RationalSchwartzSpace hK hPK ρ) (g : RationalSchwartzSpace hK hPK τ)
    (h : (f : rationalPoints G → ℂ) = g) :
    f ∈ rationalCuspidalLevel hK hPK ρ H ↔ g ∈ rationalCuspidalLevel hK hPK τ H := by
  rw [mem_rationalCuspidalLevel, mem_rationalCuspidalLevel, mem_rationalCuspidalSubmodule,
    mem_rationalCuspidalSubmodule, h]

set_option maxRecDepth 4096 in
/-- The integral sees the same bi-invariant cuspidal functions at the two
closed matrix heights, giving the same projected span. -/
theorem rationalProjectedLevelHeightComparison (muA : Measure (rationalPoints.map s).range)
    (χ : (rationalPoints.map s).range →* ℂˣ) (H : Subgroup (rationalPoints G)) :
    RationalProjectedLevelHeightComparisonStatement hK hPK ρ τ muA χ H := by
  intro hρ hτ
  have hSpace : schwartzSubmodule (rationalXi hK hPK) (rationalHeight (F := F) ρ) =
      schwartzSubmodule (rationalXi hK hPK) (rationalHeight (F := F) τ) := by
    unfold schwartzSubmodule
    congr 1
    funext L
    ext f
    rw [mem_levelSubmodule_iff, mem_levelSubmodule_iff]
    exact and_congr_right' ⟨nu_finite_of_closedHeight hK hPK ρ τ hρ,
      nu_finite_of_closedHeight hK hPK τ ρ hτ⟩
  let e := Space.equivOfSubmoduleEq hSpace
  have hImage : rationalCuspidalCentralLevelImage hK hPK ρ muA χ H =
      rationalCuspidalCentralLevelImage hK hPK τ muA χ H := by
    ext f
    constructor
    · rintro ⟨g, hg, hproj⟩
      have he := Space.coe_equivOfSubmoduleEq hSpace g
      exact ⟨e g, (projectedLevel_height_preserved hK hPK ρ τ H g (e g) he.symm).mp hg,
        by rw [he, hproj]⟩
    · rintro ⟨g, hg, hproj⟩
      have he := Space.coe_equivOfSubmoduleEq_symm hSpace g
      exact ⟨e.symm g, (projectedLevel_height_preserved hK hPK ρ τ H (e.symm g) g he).mpr hg,
        by rw [he, hproj]⟩
  exact congrArg (Submodule.span ℂ) hImage

end Langlands.HarishChandraSchwartz
