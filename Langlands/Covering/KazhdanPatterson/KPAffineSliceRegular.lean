import Langlands.Covering.KazhdanPatterson.KPAffineSliceWindow
import Langlands.HarmonicAnalysis.UnitConjugation.SliceRegularSet

/-! # Regularity on the affine slice of a semisimple unit -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function Set Filter _root_.Topology
open BaseChange HarmonicAnalysis.UnitConjugation

private theorem affine_adjoint_trailingDegree (F : Type*) [Field F] {B : Type*} [Ring B]
    [Algebra F B] [FiniteDimensional F B] (t : Bˣ) (ht : ∀ b : B, Commute t.val b) (x : B) :
    (adjointEndomorphism F (t.val * (1 + x))).charpoly.natTrailingDegree =
      (adjointEndomorphism F x).charpoly.natTrailingDegree := by
  let f : Module.End F B := adjointEndomorphism F x
  let d : Module.End F B := adjointEndomorphism F (t.val * (1 + x))
  have hd (b : B) : d b = t.val * f b := by
    change t.val * (1 + x) * b - b * (t.val * (1 + x)) = t.val * (x * b - b * x)
    rw [← mul_assoc b, ← (ht b).eq]
    simp only [mul_add, add_mul, mul_one, mul_assoc, add_sub_add_left_eq_sub, mul_sub]
  have hi (b : B) (n : ℕ) : (d ^ n) b = t.val ^ n * (f ^ n) b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hd, ih]
      change t.val * (x * (t.val ^ n * _) - (t.val ^ n * _) * x) = _
      rw [← mul_assoc x, ← ((ht x).pow_left n).eq, mul_assoc, mul_assoc (t.val ^ n),
        ← mul_sub, ← mul_assoc]
      rfl
  have he : d.maxGenEigenspace 0 = f.maxGenEigenspace 0 := by
    ext b
    simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero, hi]
    apply exists_congr
    intro n
    exact (t.isUnit.pow n).mul_right_eq_zero
  rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  exact congrArg (fun V : Submodule F B => Module.finrank F V) he

private theorem centralizer_trailingDegree {F R : Type*} [Field F] [Ring R] [Algebra F R]
    [FiniteDimensional F R] {s : R} {B : Subalgebra F R}
    (he : B = Subalgebra.centralizer F {s})
    (hc : IsCompl B.toSubmodule (adjointEndomorphism F s).range)
    (x : B) (ht : ∀ r : R, r * x.val = x.val * r → r ∈ B) :
    (adjointEndomorphism F x.val).charpoly.natTrailingDegree =
      (adjointEndomorphism F x).charpoly.natTrailingDegree := by
  subst B
  apply natTrailingDegree_charpoly_adjoint_slice hc x
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have hw' : x.val * w.val - w.val * x.val = 0 := congrArg Subtype.val hw
  apply Subtype.ext
  exact (Submodule.disjoint_def.mp hc.disjoint) w.val (ht w.val (sub_eq_zero.mp hw').symm) w.property

variable {F R : Type*} [NontriviallyNormedField F] [NormedRing R] [NormedAlgebra F R]
  (g : Rˣ)
local notation "S" => adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) g)

/-- The base point of the affine slice as a central unit of its fixed algebra. -/
def kpFixedBaseUnit : Sˣ where
  val := ⟨g.val, by
    change g.val * g.val * (g⁻¹).val = g.val
    rw [mul_assoc, Units.mul_inv, mul_one]⟩
  inv := ⟨(g⁻¹).val, by
    change g.val * (g⁻¹).val * (g⁻¹).val = (g⁻¹).val
    rw [Units.mul_inv, one_mul]⟩
  val_inv := Subtype.ext (Units.mul_inv g)
  inv_val := Subtype.ext (Units.inv_mul g)

theorem kpFixedBaseUnit_commute (x : S) : Commute (kpFixedBaseUnit (F := F) g).val x := by
  have hx : g.val * x.val * (g⁻¹).val = x.val := x.property
  change (kpFixedBaseUnit (F := F) g).val * x = x * (kpFixedBaseUnit (F := F) g).val
  apply Subtype.ext
  change g.val * x.val = x.val * g.val
  simpa [mul_assoc] using congrArg (· * g.val) hx

variable [FiniteDimensional F R] [PerfectField F]

theorem kpAffineSlice_trailingDegree (hg : (Algebra.lmul F R g.val).IsSemisimple)
    (x : S) (ht : ∀ r : R, r * kpAffineSlice g x = kpAffineSlice g x * r → r ∈ S) :
    (adjointEndomorphism F (kpAffineSlice g x)).charpoly.natTrailingDegree =
      (adjointEndomorphism F x).charpoly.natTrailingDegree := by
  have hc : IsCompl (S).toSubmodule (adjointEndomorphism F g.val).range := by
    rw [kpFixedAlgebra_eq_centralizer]
    exact isCompl_centralizer_range_adjoint hg
  let t := kpFixedBaseUnit (F := F) g
  exact (centralizer_trailingDegree (kpFixedAlgebra_eq_centralizer g) hc (t.val * (1 + x)) ht).trans
    (affine_adjoint_trailingDegree F t (kpFixedBaseUnit_commute g) x)

/-- If the saturation contains an open set and each slice point has its centralizer
in the fixed algebra, regular slice parameters project to regular ambient elements. -/
theorem kpAffineSlice_regular (hg : (Algebra.lmul F R g.val).IsSemisimple)
    {V : Set S} (ht : ∀ x : V, ∀ r : R,
      r * kpAffineSlice g x.val = kpAffineSlice g x.val * r → r ∈ S)
    (ho : (interior (conjugationSaturation (kpAffineSlice g '' V))).Nonempty)
    (x : V) (hx : x.val ∈ regularSet F S) : kpAffineSlice g x.val ∈ regularSet F R := by
  obtain ⟨a, ha, hr⟩ := dense_iff_inter_open.mp (dense_regularSet F R) _ isOpen_interior ho
  obtain ⟨u, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_conjugationSaturation_iff.mp (interior_subset ha)
  have hyr := (conj_mem_regularSet_iff F u (kpAffineSlice g y)).mp hr
  have hle := lieAlgebraRank_le F y
  rw [← kpAffineSlice_trailingDegree g hg y (ht ⟨y, hy⟩),
    (mem_regularSet_iff F _).mp hyr] at hle
  have hge := lieAlgebraRank_le F (kpAffineSlice g x.val)
  rw [kpAffineSlice_trailingDegree g hg x.val (ht x), (mem_regularSet_iff F _).mp hx] at hge
  rw [mem_regularSet_iff, kpAffineSlice_trailingDegree g hg x.val (ht x),
    (mem_regularSet_iff F _).mp hx, le_antisymm hle hge]

end Langlands.KazhdanPatterson
