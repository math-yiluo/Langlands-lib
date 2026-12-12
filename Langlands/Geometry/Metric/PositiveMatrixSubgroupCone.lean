import Langlands.Geometry.Metric.PositiveMatrixMetric

/-! # The positive cone of a subgroup of real matrix units -/

noncomputable section

open Matrix

namespace Langlands.Geometry.Metric.PositiveMatrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The positive definite elements of a matrix subgroup, with the inherited metric. -/
abbrev SubgroupCone (S : Subgroup (GL n ℝ)) :=
  {A : PositiveMatrix n // A.unit ∈ S}

namespace SubgroupCone

variable {S : Subgroup (GL n ℝ)}

instance : One (SubgroupCone S) := ⟨⟨1, S.one_mem⟩⟩

@[simp] theorem coe_one : (1 : SubgroupCone S).val = 1 := rfl

/-- The positive cone of a closed subgroup is complete. -/
theorem completeSpace (hS : IsClosed (S : Set (GL n ℝ))) :
    CompleteSpace (SubgroupCone S) :=
  (hS.preimage continuous_unit).isComplete.completeSpace_coe

variable (hstar : ∀ ⦃g⦄, g ∈ S → star g ∈ S)

/-- Congruence by a subgroup element preserves its positive cone. -/
def congr (g : S) (A : SubgroupCone S) : SubgroupCone S :=
  ⟨PositiveMatrix.congr g.val A.val, S.mul_mem (S.mul_mem g.property A.property) (hstar g.property)⟩

@[simp] theorem coe_congr (g : S) (A : SubgroupCone S) :
    (congr hstar g A).val = PositiveMatrix.congr g.val A.val := rfl

/-- A subgroup stable under the adjoint acts on its positive cone by congruence. -/
@[implicit_reducible]
def mulAction : MulAction S (SubgroupCone S) where
  smul := congr hstar
  one_smul A := Subtype.ext (congr_one_left A.val)
  mul_smul g h A := Subtype.ext (congr_mul g.val h.val A.val)

/-- Congruence by a subgroup element is an isometry of its cone. -/
theorem isometry_congr (g : S) : Isometry (congr hstar g) :=
  Isometry.of_dist_eq fun A B => logDistance_congr g.val A.val B.val

variable (hpower : ∀ (A : SubgroupCone S) (t : ℝ), (power A.val t).unit ∈ S)

/-- The positive-power segment stays in the subgroup cone. -/
def segment (A B : SubgroupCone S) (t : ℝ) : SubgroupCone S :=
  let g : S := ⟨root A.val, hpower A (1 / 2)⟩
  let C := congr hstar g⁻¹ B
  congr hstar g ⟨power C.val t, hpower C t⟩

@[simp] theorem coe_segment (A B : SubgroupCone S) (t : ℝ) :
    (segment hstar hpower A B t).val = PositiveMatrix.segment A.val B.val t := rfl

theorem dist_segment (A B : SubgroupCone S) (s t : ℝ) :
    dist (segment hstar hpower A B s) (segment hstar hpower A B t) = |t - s| * dist A B :=
  PositiveMatrix.dist_segment A.val B.val s t

include hstar hpower in
/-- The subgroup cone inherits the semi-parallelogram law. -/
theorem isNonpositivelyCurved : KP.IsNonpositivelyCurved (SubgroupCone S) :=
  fun A B => ⟨segment hstar hpower A B (1 / 2), fun Z =>
    isNPCMidpoint_segment A.val B.val Z.val⟩

include hstar hpower in
/-- The positive elements of the subgroup are exactly the products `g * star g`. -/
theorem range_unit_eq :
    Set.range (fun A : SubgroupCone S => A.val.unit) = Set.range (fun g : S => g.val * star g.val) := by
  ext M
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨⟨root A.val, hpower A (1 / 2)⟩, ?_⟩
    change root A.val * star (root A.val) = A.val.unit
    rw [star_root, root_mul_self]
  · rintro ⟨g, rfl⟩
    exact ⟨congr hstar g 1, by simp⟩

end SubgroupCone

end Langlands.Geometry.Metric.PositiveMatrix
