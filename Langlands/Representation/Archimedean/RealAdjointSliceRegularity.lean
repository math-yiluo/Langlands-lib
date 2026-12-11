import Langlands.Algebra.NestedAdjointEngel
import Langlands.Analysis.Local.PolynomialZeroSet
import Langlands.Representation.Archimedean.RealAdjointCentralizerWeightedSliceAction
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Lie algebra regularity in a real semisimple centralizer slice -/

noncomputable section

open LieAlgebra LieSubalgebra Module MeasureTheory Set TopologicalSpace
open scoped ContDiff
open Langlands.Algebra Langlands.Geometry.Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The regular locus for the adjoint Lie algebra action. -/
def realAdjointRegularSet (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] : Set L :=
  {x | LieAlgebra.IsRegular ℝ x}

private theorem realAdjointRegularSet_eq_preimage :
    let b := Module.finBasis ℝ L
    let p := (LinearMap.polyCharpoly (ad ℝ L).toLinearMap b).coeff (LieAlgebra.rank ℝ L)
    realAdjointRegularSet L = b.equivFun ⁻¹' {v | p.eval v ≠ 0} := by
  intro b p
  ext x
  exact isRegular_iff_coeff_polyCharpoly_rank_ne_zero ℝ b x

/-- The Lie algebra regular locus is open. -/
theorem isOpen_realAdjointRegularSet : IsOpen (realAdjointRegularSet L) := by
  rw [realAdjointRegularSet_eq_preimage]
  exact (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const).preimage
    (Module.finBasis ℝ L).equivFun.toContinuousLinearEquiv.continuous

/-- The Lie algebra regular locus is dense, by polynomial nonvanishing. -/
theorem dense_realAdjointRegularSet : Dense (realAdjointRegularSet L) := by
  let b := Module.finBasis ℝ L
  let p := (LinearMap.polyCharpoly (ad ℝ L).toLinearMap b).coeff (LieAlgebra.rank ℝ L)
  have hp : p ≠ 0 := polyCharpoly_coeff_rank_ne_zero ℝ L b
  have hae : ∀ᵐ v : Fin (finrank ℝ L) → ℝ, p.eval v ≠ 0 := by
    rw [MeasureTheory.volume_pi]
    exact Langlands.Analysis.ae_eval_ne_zero volume (finrank ℝ L) p hp
  rw [realAdjointRegularSet_eq_preimage]
  exact ((volume : Measure (Fin (finrank ℝ L) → ℝ)).dense_of_ae hae).preimage
    b.equivFun.toContinuousLinearEquiv.isOpenMap

private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L

/-- A product of adjoint exponentials acts by a real Lie algebra automorphism. -/
def realAdjointParameterLieEquiv {d : ℕ} (b : Fin d → L) (q : Fin d → ℝ) : L ≃ₗ⁅ℝ⁆ L :=
  { (realAdjointParameterEquiv b q).toLinearEquiv with
    map_lie' := fun {x y} ↦ by
      change (realAdjointParameterEquiv b q : L →L[ℝ] L) ⁅x, y⁆ =
        ⁅(realAdjointParameterEquiv b q : L →L[ℝ] L) x,
          (realAdjointParameterEquiv b q : L →L[ℝ] L) y⁆
      rw [coe_realAdjointParameterEquiv, adjointParameterProduct_map_lie] }

@[simp]
theorem realAdjointParameterLieEquiv_apply {d : ℕ} (b : Fin d → L) (q : Fin d → ℝ) (x : L) :
    realAdjointParameterLieEquiv b q x = adjointParameterProduct b q x :=
  DFunLike.congr_fun (coe_realAdjointParameterEquiv b q) x

private theorem finrank_engel_map (e : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    finrank ℝ (engel ℝ (e x)) = finrank ℝ (engel ℝ x) := by
  rw [← engel_map_of_lieEquiv]
  exact (LieSubalgebra.equivMapOfInjective (f := e.toLieHom) (K := engel ℝ x)
    e.injective).toLinearEquiv.finrank_eq.symm

variable {s : L}

local notation "Z" => adjointCentralizer (K := ℝ) s
local notation "P" => LinearMap.range (ad ℝ L s)
local notation "sZ" => (Subtype.mk s (lie_self s) : adjointCentralizer (K := ℝ) s)

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

private theorem finrank_engel_affine_centralizer (hs : (ad ℝ L s).IsSemisimple) (z : Z)
    (hz : IsUnit (adjointCentralizerTransverseAction s (sZ + z))) :
    finrank ℝ (engel ℝ (s + (z : L))) = finrank ℝ (engel ℝ z) := by
  let t : Z := sZ + z
  have hs0 : ad ℝ Z sZ = 0 := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext v.2
  have ht : ad ℝ Z t = ad ℝ Z z := by rw [show t = sZ + z from rfl, map_add, hs0, zero_add]
  have htE : engel ℝ t = engel ℝ z := by
    ext y
    simp only [mem_engel_iff, ht]
  change finrank ℝ (engel ℝ (t : L)) = _
  rw [engel_nestedAdjointCentralizer t hs hz, htE]
  exact (LieSubalgebra.equivMapOfInjective (f := (Z).incl) (K := engel ℝ z)
    Subtype.val_injective).toLinearEquiv.finrank_eq.symm

/-- A semisimple centralizer has the same Lie rank as the ambient algebra.
The invertible transverse slice compares Engel dimensions. Density of the
regular locus in the slice and in the open chart image gives both inequalities. -/
theorem lieRank_adjointCentralizer (hs : (ad ℝ L s).IsSemisimple) :
    LieAlgebra.rank ℝ Z = LieAlgebra.rank ℝ L := by
  let W : Set Z := {z | adjointTransverseDeterminant s (sZ + z) ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun ((contDiff_adjointTransverseDeterminant s).continuous.comp
    (continuous_const.add continuous_id)) continuous_const
  have hz0 : IsUnit (adjointCentralizerTransverseAction s (sZ + 0)) := by
    rw [add_zero]
    exact isUnit_adjointCentralizerTransverseAction_self hs
  have hW0 : 0 ∈ W := adjointTransverseDeterminant_ne_zero_of_isUnit hz0
  have hWunit (z : Z) (hz : z ∈ W) : IsUnit (adjointCentralizerTransverseAction s (sZ + z)) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz)
  apply le_antisymm
  · let b := realAdjointCentralizerDirections s
    let j := realAdjointCentralizerInclusion s
    let J := realAdjointCentralizerSliceEquiv s hs 0 hz0
    obtain ⟨e, he0, _, heq, _, _⟩ := exists_realAdjointAffineSlice_chart b s j 0 J
      (A := univ) isOpen_univ (mem_univ _) (realAdjointCentralizerSliceEquiv_apply s hs 0 hz0)
    let U := e.source ∩ Prod.snd ⁻¹' W
    have hU : IsOpen U := e.open_source.inter (hW.preimage continuous_snd)
    have heU : IsOpen (e '' U) := (e.isOpen_image_iff_of_subset_source inter_subset_left).mpr hU
    obtain ⟨y, hy, q, hq, rfl⟩ := dense_realAdjointRegularSet.exists_mem_open heU
      ⟨e (0, 0), (0, 0), ⟨he0, hW0⟩, rfl⟩
    have hy' := (isRegular_iff_finrank_engel_eq_rank ℝ (e q)).mp hy
    rw [heq hq.1] at hy'
    change finrank ℝ (engel ℝ (adjointParameterProduct b q.1 (s + (q.2 : L)))) = _ at hy'
    rw [← realAdjointParameterLieEquiv_apply, finrank_engel_map,
      finrank_engel_affine_centralizer hs q.2 (hWunit q.2 hq.2)] at hy'
    exact hy' ▸ rank_le_finrank_engel ℝ q.2
  · obtain ⟨z, hz, hzW⟩ := dense_realAdjointRegularSet.exists_mem_open hW ⟨0, hW0⟩
    have hr := rank_le_finrank_engel ℝ (s + (z : L))
    rw [finrank_engel_affine_centralizer hs z (hWunit z hzW),
      (isRegular_iff_finrank_engel_eq_rank ℝ z).mp hz] at hr
    exact hr

/-- On the invertible transverse locus, a point in the adjoint slice is
regular exactly when its slice parameter is regular in the centralizer. -/
theorem mem_realAdjointRegularSet_affineSlice_iff (hs : (ad ℝ L s).IsSemisimple)
    {d : ℕ} (b : Fin d → L) (q : Fin d → ℝ) (z : Z)
    (hz : IsUnit (adjointCentralizerTransverseAction s (sZ + z))) :
    realAdjointAffineSlice b s (realAdjointCentralizerInclusion s) (q, z) ∈ realAdjointRegularSet L ↔
      z ∈ realAdjointRegularSet Z := by
  change LieAlgebra.IsRegular ℝ (adjointParameterProduct b q (s + (z : L))) ↔ LieAlgebra.IsRegular ℝ z
  rw [isRegular_iff_finrank_engel_eq_rank, isRegular_iff_finrank_engel_eq_rank,
    ← realAdjointParameterLieEquiv_apply, finrank_engel_map,
    finrank_engel_affine_centralizer hs z hz, lieRank_adjointCentralizer hs]

end Langlands.Archimedean
