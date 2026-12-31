import Langlands.Endoscopy.GeometricTransfer.ArchNormMap

/-! # Smooth target parameters for the geometric norm -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.GeometricNorm
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
open TorusCharacteristic
open private charpoly_smooth from Langlands.Endoscopy.GeometricTransfer.ArchCharacteristic

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {n : ℕ}
local notation "extH" => rationalExtend F (AlgebraicClosure F) H

variable (e : TwistedTrace.Embedding F) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (N : NormData α θ) (A : TwistedTrace.Coordinates θ)
  (σ : MatrixRepresentation (geometricGroup H) (Fin n))

theorem targetValue_geometric {x y : rationalPoints H} (h : geometricConjugate θ x y) :
    targetValue e N A σ y = targetValue e N A σ x := by
  obtain ⟨g, hg⟩ := (StableRepresentatives.geometricConjugate_iff _ _ _).mp h
  unfold targetValue
  rw [← rationalExtend_eq_baseChangeBasePoint, ← rationalExtend_eq_baseChangeBasePoint, ← hg]
  exact targetPoint_conj e N A σ g _

private def rep : rationalPoints H →* GL (Fin n) ℂ :=
  (Matrix.GeneralLinearGroup.map e.map).comp (σ.rationalMatrix.comp (extH))

private def origin : GL (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.map e.map (σ.rationalMatrix N.chart.e'⁻¹)

private theorem value_eq : targetValue e N A σ = fun x =>
    (A.complexValue e x, pair (rep e σ x * origin e N σ)) := by
  funext x
  refine Prod.ext (targetValue_fst e N A σ x) ?_
  simp only [targetValue, targetPoint, rep, origin, MonoidHom.comp_apply,
    rationalExtend_eq_baseChangeBasePoint, map_mul]

variable [IsAffine H.X.left]

omit [IsAffineHom H.X.hom] in
private theorem continuous_rep : Continuous (rep e σ) := by
  let T : TwistedTrace.Geometric (Iso.refl H) := ⟨n, σ, 0, by simp⟩
  exact Units.isOpenEmbedding_val.continuous_iff.mpr (e.continuous_matrix T)

theorem continuous_targetValue : Continuous (targetValue e N A σ) := by
  rw [value_eq]
  exact (A.continuous e).prodMk (continuous_pair.comp ((continuous_rep e σ).mul continuous_const))

private theorem smooth_coeff : ContDiff ℝ ∞ (coeff (K := ℂ) (n := n)) :=
  contDiff_pi.mpr fun i => charpoly_smooth i.val

/-- Smoothness after pullback from the target to the auxiliary Lie group. -/
theorem smooth_targetValue [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
    [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (π : rationalPoints J →* rationalPoints H) (hπ : Continuous π) :
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, Space A n) ∞ (targetValue e N A σ ∘ π) := by
  let _ := rationalPoint_locallyCompactSpace F J
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints J) 𝓘(ℝ, W)
  let _ : MeasurableSpace (rationalPoints J) := borel _
  let _ : BorelSpace (rationalPoints J) := ⟨rfl⟩
  let B := Matrix (Fin n) (Fin n) ℂ
  let τ := (rep e σ).comp π
  have ht : Continuous τ := (continuous_rep e σ).comp hπ
  have hτ := Langlands.LinearLieGroup.finiteDimensionalUnitHomSmooth W (rationalPoints J) B
    Measure.haar τ ht
  let b : Bˣ := origin e N σ
  have hv := Units.contMDiff_val.comp hτ
  have hp : ContDiff ℝ ∞ (fun m : B => coeff (m * b.val)) :=
    smooth_coeff.comp (contDiff_id.mul contDiff_const)
  have hq : ContDiff ℝ ∞ (fun m : B => coeff ((b⁻¹).val * m)) :=
    smooth_coeff.comp (contDiff_const.mul contDiff_id)
  have he : (fun x => pair (τ x * b)) = fun x =>
      (coeff ((τ x).val * b.val), coeff ((b⁻¹).val * (τ x⁻¹).val)) := by
    funext x
    rw [pair, mul_inv_rev, map_inv, Units.val_mul, Units.val_mul]
  rw [value_eq]
  have hs := (hp.contMDiff.comp hv).prodMk_space
    (hq.contMDiff.comp (hv.comp (contMDiff_inv 𝓘(ℝ, W) ∞)))
  refine (A.smooth e W π hπ).prodMk_space (g := fun x => pair (τ x * b)) ?_
  rw [he]
  exact hs

private theorem coeff_mul_unipotent {U M : GL (Fin n) ℂ} (h : Commute U M)
    (hu : IsNilpotent (U.val - 1)) : coeff (U * M).val = coeff M.val := by
  have hc : Commute U.val M.val := congrArg Units.val h.eq
  have hd := hc.sub_left (Commute.one_left _)
  have he : (U * M).val = M.val + (U.val - 1) * M.val := by
    rw [Units.val_mul, sub_mul, one_mul, add_sub_cancel]
  funext i
  rw [he, coeff, coeff, CentralChart.charpoly_add (hd.symm.mul_right (Commute.refl _))
    (hd.isNilpotent_mul_right hu)]

private theorem pair_mul_unipotent {U M : GL (Fin n) ℂ} (h : Commute U M)
    (hu : IsNilpotent (U.val - 1)) : pair (U * M) = pair M := by
  refine Prod.ext (coeff_mul_unipotent h hu) ?_
  have he := coeff_mul_unipotent ((Commute.refl U).mul_right h).inv_right hu
  rw [show U * (U * M)⁻¹ = M⁻¹ by rw [h.eq, mul_inv_rev, mul_inv_cancel_left]] at he
  exact he.symm

open TraceFormula.GeometricKernel

omit [IsAffine H.X.left] in
theorem targetValue_jordan (hH : IsConnectedReductive H) :
    JordanParameter θ (targetValue e N A σ) where
  decomposes := (A.complexValue_jordan e hH).decomposes
  constant s hs g hg hu := by
    refine Prod.ext ?_ ?_
    · rw [targetValue_fst, targetValue_fst]
      exact (A.complexValue_jordan e hH).constant s hs g hg hu
    change (rationalTwist θ).conj g s = s at hg
    have he := StableRepresentatives.conj_ext θ g s
    rw [hg] at he
    have hc := translate_conj N (extH g) (extH s)
    rw [← he, eq_comm, mul_assoc, inv_mul_eq_iff_eq_mul] at hc
    have hm : Commute (extH g) (extH s * N.chart.e'⁻¹) := hc.symm
    have hn := (isUnipotentSection_rationalExtend hH hu n σ).map e.map.mapMatrix
    rw [map_sub, map_one] at hn
    simp only [targetValue, targetPoint, ← rationalExtend_eq_baseChangeBasePoint]
    rw [show (rationalTwist θ).left g s = g * s from rfl, map_mul (extH), mul_assoc,
      map_mul σ.rationalMatrix, map_mul (Matrix.GeneralLinearGroup.map e.map)]
    exact pair_mul_unipotent ((hm.map σ.rationalMatrix).map (Matrix.GeneralLinearGroup.map e.map)) hn

end Langlands.Endoscopy.GeometricTransfer.GeometricNorm
