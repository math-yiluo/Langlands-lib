import Langlands.Stabilization.Local.WeightedReal.RealHeightProjection
import Langlands.Stabilization.Local.WeightedReal.CutoffExtensionProof
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Langlands.GroupScheme.Rational.PointTopology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Smoothness and change of real height coordinates

This module proves `RealHeightProjectionStatement` (Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.1.2–3, pp. 473–474):
smoothness of `realHeight`, its affine change under a translated chart
`x ↦ j(x) y`, and cutoffs equal to one near projected compact sets. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G} {β : M ≅ M}
    {m n : ℕ}

/-- The real height `x ↦ (a i + log |χ i (x)|)_i` is smooth on a finite-dimensional
real Lie group structure on the real points. -/
theorem contMDiff_realHeight [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c})
    (a : Fin n → ℝ) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ (realHeight χ a) := by
  let := rationalPoint_t2Space ℝ G
  let : LocallyCompactSpace (rationalPoints G) :=
    ChartedSpace.locallyCompactSpace V (rationalPoints G)
  apply contMDiff_pi_module_iff.mpr
  intro i
  let ρ := rationalCharacterEval (χ i).val
  have hρ := Langlands.LinearLieGroup.finiteDimensionalUnitHomSmooth
    V (rationalPoints G) ℝ Measure.haar ρ (continuous_rationalCharacterEval G (χ i).val)
  have hval : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun x => (ρ x : ℝ)) :=
    Units.contMDiff_val.comp hρ
  simp only [realHeight, Real.log_abs]
  apply ContMDiff.add contMDiff_const
  intro x
  exact (Real.contDiffAt_log.mpr (ρ x).ne_zero).contMDiffAt.comp x (hval x)

/-- At a fixed real point `x`, the map `c ↦ log (c(x))` on rational characters is
additive. Mathlib's `Real.log` satisfies `Real.log |t| = Real.log t`, so these are the
logarithmic absolute values used in `realHeight`. -/
private def logEval (x : rationalPoints M) : rationalCharacters M →+ ℝ where
  toFun c := Real.log (rationalCharacterEval c x : ℝ)
  map_zero' := by rw [rationalCharacterEval_zero, Units.val_one, Real.log_one]
  map_add' c d := by
    rw [rationalCharacterEval_add, Units.val_mul]
    exact Real.log_mul (rationalCharacterEval c x).ne_zero (rationalCharacterEval d x).ne_zero

/-- The projection formula in the translated chart `x ↦ j(x) y`: if the restrictions
satisfy `j^* χ_i = ∑_k R_{ik} ψ_k`, then the ambient height of `j(x) y` is the affine
image `projectRealHeight` of the Levi height of `x`. -/
theorem realHeight_map (j : M ⟶ G) (y : rationalPoints G)
    (χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c})
    (ψ : Fin m → {c : rationalCharacters M // characterRestrict β.hom c = c})
    (a : Fin n → ℝ) (v : Fin m → ℝ) (R : Fin n → Fin m → ℤ)
    (hR : ∀ i, characterRestrict j (χ i).val = ∑ k, R i k • (ψ k).val) (x : rationalPoints M) :
    realHeight χ a (rationalPoints.map j x * y) =
      projectRealHeight R (realHeight χ a y) v (realHeight ψ v x) := by
  funext i
  have he := congrArg (logEval x) (hR i)
  simp only [map_sum, map_zsmul, zsmul_eq_mul, logEval, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, rationalCharacterEval_characterRestrict] at he
  simp only [projectRealHeight, realHeight, Real.log_abs, map_mul, Units.val_mul,
    Real.log_mul (rationalCharacterEval _ _).ne_zero (rationalCharacterEval _ _).ne_zero,
    add_sub_cancel_left]
  rw [he]
  abel

/-- Smoothness of real heights, the projection formula in translated charts, and
smooth compactly supported cutoffs equal to one near projected supports. -/
theorem realHeightProjection : RealHeightProjectionStatement := by
  constructor
  · intro G _ _ V _ _ _ _ _ α n χ a
    exact contMDiff_realHeight V χ a
  intro G M α β j y n m χ ψ a v R hR
  let P := projectRealHeight R (realHeight χ a y) v
  have hc : Continuous P := by
    unfold P projectRealHeight
    fun_prop
  have hmap := realHeight_map j y χ ψ a v R hR
  have cut (K : Set (Fin m → ℝ)) (hK : IsCompact K) :
      ∃ c : ManifoldTestFunction 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ),
        ∀ Y ∈ K, ∀ᶠ Z in 𝓝 (P Y), c.val Z = 1 := by
    obtain ⟨L, hL, hsub⟩ := exists_compact_superset (hK.image hc)
    obtain ⟨c, he⟩ := exists_height_cutoff_on (Fin n → ℝ) hL
    refine ⟨c, fun Y hY => ?_⟩
    exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp (hsub ⟨Y, hY, rfl⟩)) he
  refine ⟨hc, hmap, cut, ?_⟩
  intro b
  obtain ⟨c, he⟩ := cut _ b.property.2
  refine ⟨c, he, fun x => ?_⟩
  by_cases hx : b.val (realHeight ψ v x) = 0
  · rw [hx, mul_zero]
  · have h1 := (he _ (subset_tsupport b.val hx)).self_of_nhds
    rw [hmap, h1, one_mul]

end Langlands.Stabilization.Local.WeightedReal
