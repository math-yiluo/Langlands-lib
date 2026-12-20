import Langlands.Endoscopy.Weighted.LocalExponential.GraphReduction
import Langlands.Endoscopy.Weighted.LocalExponential.LocalRadius
import Langlands.Endoscopy.Weighted.LocalExponential.TorusEstimate
import Langlands.Endoscopy.Weighted.LocalExponential.LieSpectrum
import Langlands.Endoscopy.Weighted.Exponential.ToralSpectrum

/-! # Exponential bijection over a nonarchimedean local field -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField LocalGalois Langlands.AlgebraicGeometry.PointTopology
open LocalExp

universe u

set_option backward.isDefEq.respectTransparency false

namespace LocalExp

set_option maxHeartbeats 1000000 in
private theorem bounds_on_torus {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (hb : WaldspurgerGroupBound K G) {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (j : T.toGrp ⟶ G) (hj : IsMaximalTorus j) {n : ℕ} (ρ : MatrixRepresentation T.toGrp (Fin n))
    {R : ℝ} (hr : 0 < R) (hr1 : R < 1) :
    letI := localNormedField K
    R ^ (residueChar K - 1) = ‖(residueChar K : K)‖ →
    (∀ X : lieKernel T.toGrp K, ∀ z : AlgebraicClosure K,
      ((ρ.tangentMatrix K X).map (algebraMap K (AlgebraicClosure K))).charpoly.IsRoot z →
      spectralNorm K _ z < 1 → spectralNorm K _ z < R) ∧
    (∀ t : rationalPoints T.toGrp, ∀ z : AlgebraicClosure K,
      ((ρ.rationalMatrix t).val.map (algebraMap K (AlgebraicClosure K))).charpoly.IsRoot z →
      spectralNorm K _ (z - 1) < 1 → spectralNorm K _ (z - 1) < R) := by
  obtain ⟨L, _, _, hfin, hgal, hsplit⟩ := torusFiniteGaloisSplitting K T.toGrp hj.1
  let f : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨e, _, he, _, hnum⟩ := lattice_bound (K := K) (L := L) (T := T) hb j hj.2.1 f hsplit
  let := localNormedField K
  let := Ramification.Wintenberger.localField_isPerfectResidueLocalField K
  intro hrp
  have hp := residue_norm_lt_one K
  have ho := norm_pow_le_of_ord K (p := residueChar K) he
  exact ⟨torus_tangent_estimate (K := K) (L := L) (T := T) ρ hp ho hnum hr hr1 hrp f hsplit,
    torus_point_estimate (K := K) (L := L) (T := T) ρ hp ho hnum hr hr1 hrp f hsplit⟩

end LocalExp

local instance {K : Type u} [Field K] [TopologicalSpace K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology K G.X

set_option maxHeartbeats 1600000 in
/-- Under the group bound, the matrix exponential graph gives the full bijection. -/
theorem localExponential : LocalExponentialStatement.{u} := by
  intro K _ _ _ _ _ G hG
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology K G.X
  intro hb
  let := localNormedField K
  let := localNormedField_ultrametric K
  let := localNormedField_complete K
  let := local_nonarchimedean K
  let := spectralNorm.normedField K (AlgebraicClosure K)
  let := spectralNorm.normedAlgebra K (AlgebraicClosure K)
  let : IsUltrametricDist (AlgebraicClosure K) := IsUltrametricDist.of_normedAlgebra K
  obtain ⟨R, hr, hr1, hrp⟩ := exists_radius K
  have hp := residue_norm_lt_one K
  have hfac := factorial_bound (norm_nat_lt_one hp) hr hr1.le hrp
  refine of_spectral_bounds (K := K) (G := G) (E := AlgebraicClosure K) hr hr1.le hfac hp ?_ ?_
  · intro X hX n ρ z hz
    have hz1 := norm_root_lt_one (hX n ρ) hz
    rw [← Matrix.charpoly_map] at hz
    obtain ⟨T, j, hj, Y, hY⟩ := tangent_root_on_torus ρ X.toMul hz
    exact (bounds_on_torus (T := T) hb j hj (ρ.restrict j) hr hr1 hrp).1 Y z hY hz1
  · intro g hg n ρ z hz
    let M := fun x : rationalPoints G =>
      (ρ.rationalMatrix x).val.map (algebraMap K (AlgebraicClosure K))
    have hM : Continuous M := continuous_matrix fun i j =>
      (continuous_algebraMap K (AlgebraicClosure K)).comp (ρ.continuous_rationalMatrix_entry i j)
    have hS : IsClosed {w : AlgebraicClosure K | ‖w - 1‖ < R} := by
      simpa only [Metric.ball, dist_eq_norm] using
        IsUltrametricDist.isClosed_ball (1 : AlgebraicClosure K) R
    have htor : ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (j : T.toGrp ⟶ G),
        IsMaximalTorus j → ∀ [IsAffine T.toGrp.X.left] (t : rationalPoints T.toGrp),
          IsTopUnipotent (residueChar K) t → ∀ w,
            (M (rationalPoints.map j t)).charpoly.IsRoot w → ‖w - 1‖ < R := by
      intro T j hj _ t ht w hw
      have hroot : (((ρ.restrict j).rationalMatrix t).val.map
          (algebraMap K (AlgebraicClosure K))).charpoly.IsRoot w := by
        rw [MatrixRepresentation.rationalMatrix_restrict]
        exact hw
      have hp' : ‖(residueChar K : AlgebraicClosure K)‖ < 1 := by
        rw [← map_natCast (algebraMap K (AlgebraicClosure K)), norm_algebraMap']
        exact hp
      have hw1 := norm_root_sub_one_lt_one hp' (topUnipotent_matrix ht (ρ.restrict j)) hroot
      exact (bounds_on_torus (T := T) hb j hj (ρ.restrict j) hr hr1 hrp).2 t w hroot hw1
    have h : ‖z + 1 - 1‖ < R := ToralDensity.of_tori hG hp M hM hS htor g hg _ (root_add_one hz)
    rwa [add_sub_cancel_right] at h

end Langlands.Endoscopy.Weighted
