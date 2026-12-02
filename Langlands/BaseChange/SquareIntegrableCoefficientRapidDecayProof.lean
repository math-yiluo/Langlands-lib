import Langlands.BaseChange.SquareIntegrableCoefficientRapidDecayStatement
import Langlands.BaseChange.GeneralLinearActualXiBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSquareIntegrableDecayProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDiscreteSeriesOrbitFiniteness
import Langlands.Representation.Plancherel.CentralSubgroupComparisonProof
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.Smooth.Transfer.GroupEquivalence
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof

/-! # Proof of `SquareIntegrableCoefficientRapidDecayStatement` -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.BaseChange

open JacquetLanglands GeneralLinearActual

attribute [local instance] isAffine_G isAffineHom_G locallyOfFiniteType_G topology_G
  isTopologicalGroup_G locallyCompactSpace_G

/-- Waldspurger's Corollary III.1.2 for the matrix group `GL_N(F)`, obtained from the Library's
proof on actual rational points. -/
theorem squareIntegrableCoefficientRapidDecay :
    SquareIntegrableCoefficientRapidDecayStatement.{u, uV} := by
  intro F _ _ _ _ N W _ _ π hπ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro v ℓ r
    refine ⟨‖ℓ.val (π 1 v)‖, fun g _ => ?_⟩
    have hg : g = 1 := Subsingleton.elim _ _
    subst hg
    have hX : minorSphericalWeight F 0 1 = 1 := by simp [minorSphericalWeight]
    rw [hX, matrixHeight_zero_dim, add_zero, Real.one_rpow, mul_one, mul_one]
  have hNe : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  -- the actual group and the transported representation
  let H := rationalPoints (G F N)
  let π' : Representation ℂ H W := π.comp (e F N).toMonoidHom
  have hG := isConnectedReductive_G F N
  have hi : IsMaximalSplitTorus (T := splitTorus.commGroupScheme (Spec (CommRingCat.of F))
      (ULift (Fin N))) (GroupScheme.GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F)) :=
    GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin N) F
  have hs := GroupScheme.GeneralLinear.scalarTorus_isSplitComponent (n := Fin N) F
  let s := GroupScheme.GeneralLinear.scalarTorus (Fin N) (CommRingCat.of F)
  have : SecondCountableTopology H := rationalPoint_secondCountableTopology F (G F N)
  have : T2Space H := rationalPoint_t2Space F (G F N)
  -- square integrability modulo the center on actual points
  let _ : MeasurableSpace (H ⧸ Subgroup.center H) := borel _
  have : BorelSpace (H ⧸ Subgroup.center H) := ⟨rfl⟩
  let μH : Measure (H ⧸ Subgroup.center H) := Measure.haar
  let _ := centralQuotientMeasurableSpace F N
  have := centralQuotientBorelSpace F N
  have hZ : IsSquareIntegrableModCenter π' μH :=
    isSquareIntegrableModCenter_comp_continuousMulEquiv π (e F N) μH
      (hπ (μH.map (centralQuotientCongr (e F N))))
  -- square integrability modulo the split component
  have hAc := HarishChandraSchwartz.isClosed_range_splitComponent (G F N) s hs
  have hA := hs.isCentralSplitTorus.isCentral.range_le_center
  let _ := (rationalPoints.map s).range.normal_of_le_center hA
  have := HarishChandraSchwartz.compactSpace_center_quotient_splitComponent hG hs
  let _ : MeasurableSpace (H ⧸ (rationalPoints.map s).range) := borel _
  have : BorelSpace (H ⧸ (rationalPoints.map s).range) := ⟨rfl⟩
  let μA : Measure (H ⧸ (rationalPoints.map s).range) := Measure.haar
  have hsqA : Plancherel.IsSquareIntegrableModCentralSubgroup (rationalPoints.map s).range hA
      π' μA :=
    ((Plancherel.centralSubgroupCoefficientLpComparison H (rationalPoints.map s).range hA hAc
      μA μH W π').2).mpr hZ
  have hsm : IsSmooth π' := hZ.1.1
  have hdec := HarishChandraSchwartz.rationalSquareIntegrableRapidDecay F (G F N) hG _ _ hi
    (ν₀ F N) (ν₀_generic F N) (K₀ F N) (isOpen_K₀ F N) (isCompact_K₀ F N)
    (HarishChandraSchwartz.generalLinearSimultaneousBasis F N (ν₀ F N) (ν₀_generic F N))
    (HarishChandraSchwartz.generalLinearCartanCovering F N (ν₀ F N) (ν₀_strictAnti F N)).1
    (K₀ F N) (isOpen_K₀ F N) (isCompact_K₀ F N) (isIwasawaPair_K₀ F N) N (ρ F N)
    (isClosedSubgroup_ρ F N) _ s hs μA (SmoothRep.of π' hsm) hsqA
  obtain ⟨D, C, hCpos, hXi⟩ := exists_rationalXi_le (F := F) hN
  -- transport back to the matrix group
  intro v ℓ r
  let ℓ' : SmoothDual (SmoothRep.of π' hsm).representation :=
    ⟨ℓ.val, (isSmoothVector_dual_comp_continuousMulEquiv_iff π (e F N) ℓ.val).mpr ℓ.2⟩
  obtain ⟨c, hc⟩ := hdec v ℓ' (r + D)
  refine ⟨max c 0 * C, fun y hy => ?_⟩
  set n := (e F N).symm y
  have hen : e F N n = y := by simp [n]
  have hn : n ∈ Plancherel.rationalCommonNormKernel (G F N) := by
    rw [mem_rationalCommonNormKernel_iff, hen]
    exact hy
  have h1 := hc n hn
  beta_reduce at h1 ⊢
  have hπn : ℓ'.val ((SmoothRep.of π' hsm).representation n v) = ℓ.val (π y v) := by
    change ℓ.val (π (e F N n) v) = _
    rw [hen]
  rw [hπn, rationalHeight_ρ, hen] at h1
  have hXn := hXi n
  rw [hen] at hXn
  have hσ0 : 0 ≤ matrixHeight F N y := matrixHeight_nonneg y
  have hb : 0 < 1 + matrixHeight F N y := by linarith
  have hXpos := minorSphericalWeight_pos (F := F) (n := N) y
  have hrpow : (1 + matrixHeight F N y) ^ D * (1 + matrixHeight F N y) ^ (-(r + D)) =
      (1 + matrixHeight F N y) ^ (-r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hb]
    congr 1
    ring
  have hXi0 : 0 ≤ HarishChandraSchwartz.rationalXi (isCompact_K₀ F N) (isIwasawaPair_K₀ F N) n :=
    (HarishChandraSchwartz.rationalXi_pos (isOpen_K₀ F N) (isCompact_K₀ F N)
      (isIwasawaPair_K₀ F N) n).le
  have hpow0 : 0 ≤ (1 + matrixHeight F N y) ^ (-(r + D)) := Real.rpow_nonneg hb.le _
  calc ‖ℓ.val (π y v)‖
      ≤ c * HarishChandraSchwartz.rationalXi (isCompact_K₀ F N) (isIwasawaPair_K₀ F N) n *
          (1 + matrixHeight F N y) ^ (-(r + D)) := h1
    _ ≤ max c 0 * HarishChandraSchwartz.rationalXi (isCompact_K₀ F N) (isIwasawaPair_K₀ F N) n *
          (1 + matrixHeight F N y) ^ (-(r + D)) := by
        gcongr
        exact le_max_left _ _
    _ ≤ max c 0 * (C * minorSphericalWeight F N y * (1 + matrixHeight F N y) ^ D) *
          (1 + matrixHeight F N y) ^ (-(r + D)) := by
        gcongr
    _ = max c 0 * C * minorSphericalWeight F N y * (1 + matrixHeight F N y) ^ (-r) := by
        rw [← hrpow]
        ring

end Langlands.BaseChange
