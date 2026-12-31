import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.SplitTorusGenericWeights
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Properness of characteristic data on a simultaneously diagonalizable group -/

noncomputable section
open Set Topology MulOpposite CategoryTheory AlgebraicGeometry
open scoped Matrix NNReal
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.TorusCharacteristic

variable {K : Type*} [NormedField K] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) K

/-- The nonleading coefficients of a characteristic polynomial. -/
def coeff (M : Mat) (j : Fin n) : K := M.charpoly.coeff j.val

theorem continuous_coeff : Continuous (coeff (K := K) (n := n)) :=
  continuous_pi fun j => Langlands.BaseChange.continuous_matrix_charpoly_coeff j.val

/-- The coefficients for a matrix and for its inverse. -/
def pair (M : GL (Fin n) K) := (coeff M.val, coeff (M⁻¹).val)

theorem continuous_pair : Continuous (pair (K := K) (n := n)) :=
  (continuous_coeff.comp Units.continuous_val).prodMk
    (continuous_coeff.comp (Units.continuous_val.comp continuous_inv))

private theorem root_bound (M : Mat) (x : K) (hx : M.charpoly.IsRoot x) :
    ‖x‖ ≤ ‖coeff M‖ + 1 := by
  have hb := hx.norm_lt_cauchyBound M.charpoly_monic.ne_zero
  rw [Polynomial.cauchyBound, M.charpoly_monic.leadingCoeff, nnnorm_one, div_one,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hb
  have h : ‖x‖₊ ≤ ‖coeff M‖₊ + 1 := hb.le.trans (add_le_add_left
    (Finset.sup_le fun j hj => nnnorm_le_pi_nnnorm (coeff M) ⟨j, Finset.mem_range.mp hj⟩) _)
  exact_mod_cast h

private theorem diag_bound (B : GL (Fin n) K) (M : Mat) (d : Fin n → K)
    (hd : (B⁻¹).val * M * B.val = Matrix.diagonal d) (i : Fin n) :
    ‖d i‖ ≤ ‖coeff M‖ + 1 := by
  apply root_bound
  rw [← Matrix.charpoly_units_conj' B, ← Matrix.coe_units_inv, hd, Matrix.charpoly_diagonal,
    ← Polynomial.dvd_iff_isRoot]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

variable {T : Type*} [Group T] [TopologicalSpace T]
  (ρ : T →* GL (Fin n) K) (B : GL (Fin n) K)
  (diag : ∀ t, ∃ d, (B⁻¹).val * (ρ t).val * B.val = Matrix.diagonal d)

private def box (B : GL (Fin n) K) (R : ℝ) : Set Mat :=
  (fun d => B.val * Matrix.diagonal d * (B⁻¹).val) ''
    (Set.pi univ fun _ => Metric.closedBall 0 (R + 1))

omit [TopologicalSpace T] in
include diag in
private theorem mem_box (R : ℝ) (t : T) (h : ‖coeff (ρ t).val‖ ≤ R) :
    (ρ t).val ∈ box B R := by
  obtain ⟨d, hd⟩ := diag t
  refine ⟨d, fun i _ => ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (diag_bound B _ d hd i).trans (by gcongr)
  · dsimp only
    rw [← hd, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]

variable [ProperSpace K]

private theorem compact_box (R : ℝ) : IsCompact (box B R) := by
  have hc : Continuous (fun d : Fin n → K => B.val * Matrix.diagonal d * (B⁻¹).val) :=
    (continuous_const.mul continuous_id.matrix_diagonal).mul continuous_const
  exact (isCompact_univ_pi fun _ => isCompact_closedBall (0 : K) (R + 1)).image hc

include diag in
theorem proper (hρ : IsClosedEmbedding ρ) : IsProperMap (pair ∘ ρ) := by
  have hc := continuous_pair.comp hρ.continuous
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun {s} hs => ?_⟩
  obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
  have he := Units.isClosedEmbedding_embedProduct.comp hρ
  have hb := compact_box B R
  apply (he.isCompact_preimage (hb.prod (hb.image opHomeomorph.continuous))).of_isClosed_subset
    (hs.isClosed.preimage hc)
  intro t ht
  have h : ‖pair (ρ t)‖ ≤ R := hR _ ht
  refine ⟨mem_box ρ B diag R t ((norm_fst_le _).trans h), (ρ t⁻¹).val,
    mem_box ρ B diag R t⁻¹ ?_, ?_⟩
  · rw [map_inv]
    exact (norm_snd_le _).trans h
  · rw [map_inv]
    rfl

open Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

universe u

/-- Application to a closed split subtorus in a faithful algebraic representation. -/
theorem proper_torus {k : Type u} [NormedField k] [ProperSpace k]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine H.X.left]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffine S.X.left] (hS : IsSplitTorus S.toGrp)
    (j : S.toGrp ⟶ H) (hj : IsClosedSubgroup j)
    (σ : MatrixRepresentation H (Fin n)) (hσ : IsClosedSubgroup σ) :
    letI := rationalPointTopology k S.toGrp.X
    IsProperMap (fun t : rationalPoints S.toGrp => pair (σ.rationalMatrix (rationalPoints.map j t))) := by
  let := rationalPointTopology k S.toGrp.X
  let := rationalPointTopology k H.X
  have : IsClosedImmersion j.hom.hom.left := hj
  obtain ⟨I, _, P, wt, τ, hτ, hsurj⟩ :=
    SplitTorusGenericWeights.exists_splitTorusDiagonal hS (σ.restrict j)
  have he : IsClosedEmbedding (rationalPoints.map j) := isClosedEmbedding_rationalPointMap k j.hom.hom
  refine proper (σ.rationalMatrix.comp (rationalPoints.map j)) P ?_
    ((σ.isClosedEmbedding_rationalMatrix hσ).comp he)
  intro t
  obtain ⟨s, rfl⟩ := hsurj t
  refine ⟨fun i => (FlagCore.charValue wt s i : k), ?_⟩
  have h := hτ s
  rw [MatrixRepresentation.rationalMatrix_restrict] at h
  rw [MonoidHom.comp_apply, rationalPoints.map_apply, h, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc,
    Units.inv_mul, mul_one]

end Langlands.Endoscopy.GeometricTransfer.TorusCharacteristic
