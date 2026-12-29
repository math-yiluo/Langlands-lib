import Langlands.Endoscopy.LieKernel.WeylConcrete
import Langlands.LocalField.ResidueNormalizedMetricProof

/-! # Residue-normalized coordinates on the rational Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary.Norms

open scoped NNReal
open ValuativeRel MonoidWithZeroHom CharZeroLocalField LocalField

universe u

section Field

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Use the rank-one embedding of the residue-normalized metric. -/
scoped instance fieldNorm : NontriviallyNormedField F := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  let := isUniformAddGroup_of_addCommGroup (G := F)
  let v := Valued.v (R := F) (Γ₀ := ValueGroupWithZero F)
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have hq : (1 : ℝ≥0) < (residueCardinality F : ℝ≥0) := by
    exact_mod_cast residueCardinality_gt_one F
  let ρ := WithZeroMulInt.toNNReal hq.ne_zero
  let : v.RankOne :=
    { hom' := ρ.comp (e.toMulEquiv.toMonoidWithZeroHom.comp ValueGroup₀.embedding)
      strictMono' := (WithZeroMulInt.toNNReal_strictMono hq).comp
        (e.strictMono.comp ValueGroup₀.embedding_strictMono) }
  exact Valued.toNontriviallyNormedField F (ValueGroupWithZero F)

theorem field_norm (a : F) : ‖a‖ = residueNormalizedAbsoluteValue F a := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  let := isUniformAddGroup_of_addCommGroup (G := F)
  let v := Valued.v (R := F) (Γ₀ := ValueGroupWithZero F)
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have hq : (1 : ℝ≥0) < (residueCardinality F : ℝ≥0) := by
    exact_mod_cast residueCardinality_gt_one F
  let ρ := WithZeroMulInt.toNNReal hq.ne_zero
  change (↑(ρ (e (ValueGroup₀.embedding (v.restrict a)))) : ℝ) = _
  rw [v.embedding_restrict]
  rfl

scoped instance fieldUltra : IsUltrametricDist F := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  simp only [field_norm]
  exact residueNormalizedAbsoluteValue_add_le_max F x y

scoped instance fieldProper : ProperSpace F :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

scoped instance fieldNonarch : NonarchimedeanRing F := Weighted.LocalExp.local_nonarchimedean F

theorem residue_small : ‖(residueChar F : F)‖ < 1 := by
  rw [field_norm, ← map_one (residueNormalizedAbsoluteValue F), ← not_le]
  let := IsTopologicalAddGroup.rightUniformSpace F
  let := isUniformAddGroup_of_addCommGroup (G := F)
  let v := Valued.v (R := F) (Γ₀ := ValueGroupWithZero F)
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have hq : (1 : ℝ≥0) < (residueCardinality F : ℝ≥0) := by
    exact_mod_cast residueCardinality_gt_one F
  have hm := (WithZeroMulInt.toNNReal_strictMono hq).comp e.strictMono
  exact (hm (show v (residueChar F : F) < v 1 by
    rw [map_one]; exact valuation_residueChar_lt_one F)).not_ge

theorem radius [CharZero F] :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ R ^ (residueChar F - 1) = ‖(residueChar F : F)‖ := by
  have hp := residueChar_prime F
  have hn : residueChar F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have hpos : 0 < ‖(residueChar F : F)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨_, Real.rpow_pos_of_pos hpos _, ?_, Real.rpow_inv_natCast_pow hpos.le hn⟩
  exact Real.rpow_lt_one hpos.le (residue_small F) (by positivity)

end Field

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology GroupScheme.Lie AmbientExponentialProof
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

def size : ℕ := (exists_generating_representation G).choose

def rep : MatrixRepresentation G (Fin (size G)) :=
  (exists_generating_representation G).choose_spec.choose

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem closed : IsClosedSubgroup (rep G) :=
  (exists_generating_representation G).choose_spec.choose_spec.1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem generates : Algebra.adjoin (CommRingCat.of F)
    (Set.range fun p : Fin (size G) × Fin (size G) =>
      representationCoefficients G (rep G) p.1 p.2) = ⊤ :=
  (exists_generating_representation G).choose_spec.choose_spec.2

attribute [local instance] supRing supAlgebra Langlands.UltrametricMatrix.isUltrametricDist

/-- Norm induced by the differential, keeping the module topology. -/
scoped instance spaceNorm : NormedAddCommGroup (Space G) := by
  let d := (rep G).kernelDifferential F
  have hde : Topology.IsEmbedding d := isEmbedding_kernelDifferential (closed G).mono_overHom
  have hdi : Function.Injective d := kernelDifferential_injective (rep G) (closed G).mono_overHom
  let N := NormedAddCommGroup.induced (Space G) (Matrix (Fin (size G)) (Fin (size G)) F) d hdi
  let M := N.toMetricSpace.replaceTopology hde.eq_induced
  exact { N with toMetricSpace := M, dist_eq := N.dist_eq }

scoped instance normedSpace : NormedSpace F (Space G) := ⟨fun c v => by
  let d := (rep G).kernelDifferential F
  change ‖d (c • v)‖ ≤ ‖c‖ * ‖d v‖
  rw [map_smul]
  exact norm_smul_le c (d v)⟩

scoped instance spaceUltra : IsUltrametricDist (Space G) := ⟨fun a b c => by
  let d := (rep G).kernelDifferential F
  change ‖d a - d c‖ ≤ max ‖d a - d b‖ ‖d b - d c‖
  simpa only [dist_eq_norm] using IsUltrametricDist.dist_triangle_max (d a) (d b) (d c)⟩

scoped instance spaceProper : ProperSpace (Space G) := FiniteDimensional.proper F _

end Langlands.Endoscopy.LieKernel.Stationary.Norms
