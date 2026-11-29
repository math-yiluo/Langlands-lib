import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalVanishingTransport
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerEta
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSetConull
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Homogeneity of the adjoint discriminant and a centralizer dimension bound -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Module Polynomial Set

universe u v

section Scaling

variable (F : Type u) [Field F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]

/-- The distinguished coefficient scales with degree equal to the dimension
of the algebra minus its Lie algebra rank. -/
theorem adjointEta_smul (a : F) (x : A) :
    adjointEta F (a • x) = a ^ (finrank F A - lieAlgebraRank F A) * adjointEta F x := by
  classical
  let b := Module.finBasis F A
  let n := finrank F A
  let k := n - lieAlgebraRank F A
  have hRank : lieAlgebraRank F A ≤ n := by
    let : LieRing A := LieRing.ofAssociativeRing
    exact LieAlgebra.rank_le_finrank F A
  have hk : k ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact Nat.sub_le _ _
  have hIndex : Fintype.card (Fin n) - k = lieAlgebraRank F A := by
    rw [Fintype.card_fin]
    exact Nat.sub_sub_self hRank
  let M := LinearMap.toMatrix b b (adjointEndomorphism F x)
  have hM : LinearMap.toMatrix b b (adjointEndomorphism F (a • x)) = a • M := by
    rw [adjointEndomorphism_smul, map_smul]
  have hCoeff (P : Matrix (Fin n) (Fin n) F) :
      P.charpoly.coeff (lieAlgebraRank F A) = (-1) ^ k * ∑ s ∈ Finset.univ.powersetCard k,
        (P.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det := by
    rw [← hIndex, Matrix.charpoly_coeff_eq_sum_minors _ k hk]
  rw [adjointEta, adjointEta, ← LinearMap.charpoly_toMatrix _ b,
    ← LinearMap.charpoly_toMatrix _ b, hM]
  change (a • M).charpoly.coeff (lieAlgebraRank F A) =
    a ^ k * M.charpoly.coeff (lieAlgebraRank F A)
  rw [hCoeff, hCoeff, mul_left_comm (a ^ k)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  change Matrix.det (a • M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)) = _
  rw [Matrix.det_smul, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]

end Scaling

section Rank

attribute [local instance 100] LieRing.ofAssociativeRing

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A]

/-- Every algebra centralizer has dimension at least the Lie algebra rank. -/
theorem lieAlgebraRank_le_finrank_centralizer (x : A) :
    lieAlgebraRank F A ≤ finrank F (Subalgebra.centralizer F ({x} : Set A)) := by
  classical
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let : LieRing A := LieRing.ofAssociativeRing
  have hDense : Dense (regularSet F A) := Measure.dense_of_ae
    (regularSetConull F A Measure.addHaar)
  let T : A →ₗ[F] (A →L[F] A) :=
    (Module.End.toContinuousLinearMap A).toLinearMap.comp (LieAlgebra.ad F A).toLinearMap
  have hT (y : A) : (T y).toLinearMap = adjointEndomorphism F y :=
    (adjointEndomorphism_eq_ad F y).symm
  let r := finrank F (LinearMap.range (adjointEndomorphism F x))
  let U := {y : A | (r : Cardinal) ≤ (T y).toLinearMap.rank}
  have hU : IsOpen U :=
    (isOpen_setOfPred_nat_le_rank r).preimage T.continuous_of_finiteDimensional
  have hxU : x ∈ U := by
    change (r : Cardinal) ≤ (T x).toLinearMap.rank
    rw [hT, LinearMap.rank, ← Module.finrank_eq_rank]
  obtain ⟨y, hy, hyU⟩ := hDense.exists_mem_open hU ⟨x, hxU⟩
  have hr : r ≤ finrank F (adjointEndomorphism F y).range := by
    have h := show (r : Cardinal) ≤ (T y).toLinearMap.rank from hyU
    rw [hT, LinearMap.rank, ← Module.finrank_eq_rank] at h
    exact_mod_cast h
  have hY := finrank_centralizer_eq_lieAlgebraRank F hy
    (regularCentralizerStructure F A y hy).1.symm
  have hRankNullity (z : A) : finrank F (adjointEndomorphism F z).range +
      finrank F (Subalgebra.centralizer F ({z} : Set A)) = finrank F A := by
    change finrank F (adjointEndomorphism F z).range +
      finrank F (Subalgebra.centralizer F ({z} : Set A)).toSubmodule = finrank F A
    rw [centralizer_singleton_toSubmodule_eq_ker]
    exact (adjointEndomorphism F z).finrank_range_add_finrank_ker
  change finrank F (adjointEndomorphism F x).range ≤ finrank F (adjointEndomorphism F y).range at hr
  have hX := hRankNullity x
  have hY' := hRankNullity y
  omega

end Rank

/-- The homogeneous degree of the adjoint discriminant bounds every
adjoint orbit dimension over a characteristic-zero local field. -/
def AdjointDiscriminantDegreeStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A],
    (∀ (a : F) (x : A),
      adjointEta F (a • x) = a ^ (finrank F A - lieAlgebraRank F A) * adjointEta F x) ∧
    (∀ x : A, lieAlgebraRank F A ≤ finrank F (Subalgebra.centralizer F ({x} : Set A)))

theorem adjointDiscriminantDegree : AdjointDiscriminantDegreeStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _
  exact ⟨adjointEta_smul F, lieAlgebraRank_le_finrank_centralizer F⟩

end Langlands.HarmonicAnalysis.UnitConjugation
