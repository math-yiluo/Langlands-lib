import Langlands.Endoscopy.Weighted.FacetKPTameSplit
import Langlands.Endoscopy.Weighted.FacetKPTamePositive
import Langlands.Endoscopy.Weighted.FacetKPTamePositiveSplitProof

/-! # Extending tame Lie descent over a splitting field to all depths

Scaling a Lie vector by a power of a uniformizer keeps the splitting field,
the group, the witness of splitting and the building points fixed. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie Pointwise

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Over a tame splitting extension, the positive-depth comparison suffices
for every real depth by periodicity over both fields. -/
theorem kpLieTameDescentSplit_of_positiveDepth
    (hpos : KPLieTameDescentPositiveDepthSplitStatement.{u}) : KPLieTameDescentSplitStatement.{u} := by
  intro 𝔅 hV hU F _ _ _ _ l _ _ _ _ _ _ _ hval e he hp G _ hG hsplit ρ hρ emb hemb
    hP hL hPl hLl y r X
  set n : ℕ := ⌈-r⌉₊ + 1 with hn
  have hrn : 0 < r + n := by
    have := Nat.le_ceil (-r)
    rw [hn]
    push_cast
    linarith
  let ϖ : 𝒪[F] := LatticeTree.uniformizerInt F
  have hϖ : Irreducible ϖ := LatticeTree.uniformizerInt_irreducible F
  let π : Fˣ := SplitTorusValuation.uniformizerUnit F
  have hπ : (π : F) = algebraMap 𝒪[F] F ϖ := rfl
  have hπ1 : localFieldOrder F π = 1 := by
    simp [localFieldOrder, π, SplitTorusValuation.fieldOrderUnits_uniformizerUnit]
  let c : lˣ := Units.map (algebraMap F l).toMonoidHom (π ^ n)
  have hc : localFieldOrder l c = ((e * n : ℕ) : ℝ) := by
    rw [he, show localFieldOrder F (π ^ n) = n * localFieldOrder F π by
      simp [localFieldOrder], hπ1]
    push_cast
    ring
  have hbc : GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G (ϖ ^ n • X) =
      (c : l) • GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X := by
    rw [GenericLie.smul_def, GenericLie.baseChangeMap_smul, map_pow, ← hπ]
    simp [c]
  have hF := mem_lieFiltrationOnBuilding_iff_pow_smul _ hL (kpLieFiltration_isPeriodic _ hP) hϖ
    y r n X
  have hl := mem_lieFiltrationOnBuilding_iff_smul _ hLl (kpLieFiltration_isPeriodic _ hPl) c
    (e * n) hc (emb y) ((e : ℝ) * r) (GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X)
  rw [hF, hpos 𝔅 hV hU F l hval e he hp G hG hsplit ρ hρ emb hemb hP hL hPl hLl y (r + n) hrn,
    hbc, hl]
  have : (e : ℝ) * (r + n) = (e : ℝ) * r + ((e * n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [this]

/-- Moy–Prasad Lie membership descends at every real depth over a tame
splitting extension, with depth multiplied by the ramification index. -/
theorem kpLieTameDescentSplit : KPLieTameDescentSplitStatement.{u} :=
  kpLieTameDescentSplit_of_positiveDepth kpLieTameDescentPositiveDepthSplit

end Langlands.Endoscopy.Weighted.Facet
