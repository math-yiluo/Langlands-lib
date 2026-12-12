import Batteries.Tactic.OpenPrivate
import Langlands.Algebra.ComplexifiedLieRegular
import Langlands.Algebra.ReductiveFixedSpaceToral
import Langlands.Representation.Archimedean.RealAdjointSliceRegularity

noncomputable section

open Function LieAlgebra LieSubalgebra Module Set
open scoped ContDiff

namespace Langlands.Archimedean

open Langlands.Algebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

omit [FiniteDimensional ℝ L] in
private theorem exists_minimumEngelDimension (H : LieSubalgebra ℝ L) :
    ∃ x : H, ∀ y : H, finrank ℝ (engel ℝ (x : L)) ≤ finrank ℝ (engel ℝ (y : L)) := by
  classical
  let d (x : H) := finrank ℝ (engel ℝ (x : L))
  have h : ∃ n : ℕ, ∃ x : H, d x = n := ⟨d 0, 0, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec h
  refine ⟨x, fun y => ?_⟩
  change d x ≤ d y
  rw [hx]
  exact Nat.find_min' h ⟨y, rfl⟩

/-- An element of a real Lie subalgebra with minimal ambient Engel dimension. -/
def minimumEngelElement (H : LieSubalgebra ℝ L) : H :=
  (exists_minimumEngelDimension H).choose

section Transverse

variable {s : L}
local notation "C" => adjointCentralizer (K := ℝ) s
local notation "sC" => (Subtype.mk s (lie_self s) : adjointCentralizer (K := ℝ) s)

private local instance (priority := 1100) : NormedAddCommGroup C := realLieAlgebraNorm C
private local instance (priority := 1100) : NormedSpace ℝ C := realLieAlgebraNormedSpace C
private local instance : MetricSpace C := (realLieAlgebraNorm C).toMetricSpace
private local instance : UniformSpace C := (realLieAlgebraNorm C).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace C :=
  (realLieAlgebraNorm C).toMetricSpace.toUniformSpace.toTopologicalSpace

private theorem exists_nonzero_smul_transverse (hs : (ad ℝ L s).IsSemisimple) (v : C) :
    ∃ t : ℝ, t ≠ 0 ∧ IsUnit (adjointCentralizerTransverseAction s (sC + t • v)) := by
  let path (t : ℝ) := sC + t • v
  let U := {t : ℝ | adjointTransverseDeterminant s (path t) ≠ 0}
  have hpath : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hU : IsOpen U := isOpen_ne_fun
    ((contDiff_adjointTransverseDeterminant s).continuous.comp hpath) continuous_const
  have hzero : (0 : ℝ) ∈ U := by
    apply adjointTransverseDeterminant_ne_zero_of_isUnit
    change IsUnit (adjointCentralizerTransverseAction s (sC + 0 • v))
    rw [zero_smul, add_zero]
    exact isUnit_adjointCentralizerTransverseAction_self hs
  obtain ⟨t, ht, htU⟩ := (dense_compl_singleton (0 : ℝ)).exists_mem_open hU ⟨0, hzero⟩
  exact ⟨t, ht, (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr htU)⟩

end Transverse

open private finrank_engel_affine_centralizer from
  Langlands.Representation.Archimedean.RealAdjointSliceRegularity

private theorem lie_eq_zero_minimumEngelElement (H : LieSubalgebra ℝ L)
    (hH : IsToralLieSubalgebra H) (y : H)
    (z : adjointCentralizer (K := ℝ) (minimumEngelElement H : L)) :
    ⁅(y : L), (z : L)⁆ = 0 := by
  let x := minimumEngelElement H
  let s := (x : L)
  let C := adjointCentralizer (K := ℝ) s
  let v : C := ⟨y, congrArg Subtype.val (hH.1 x y)⟩
  have hs : (ad ℝ L s).IsSemisimple := hH.2 x
  obtain ⟨t, ht, htrans⟩ := exists_nonzero_smul_transverse hs v
  have hd : finrank ℝ C ≤ finrank ℝ (engel ℝ (t • v)) := by
    have h := (exists_minimumEngelDimension H).choose_spec (x + t • y)
    change finrank ℝ (engel ℝ s) ≤ finrank ℝ (engel ℝ (s + (t • v : C))) at h
    rwa [engel_eq_adjointCentralizer_of_isSemisimple hs,
      finrank_engel_affine_centralizer hs (t • v) htrans] at h
  have hinv : C.toSubmodule ∈ (ad ℝ L ((t • y : H) : L)).invtSubmodule :=
    fun _ hz => C.lie_mem (C.smul_mem t v.2) hz
  have hsem : (ad ℝ C (t • v)).IsSemisimple := (hH.2 (t • y)).restrict hinv
  rw [engel_eq_adjointCentralizer_of_isSemisimple hsem] at hd
  have htop : (adjointCentralizer (K := ℝ) (t • v)).toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hd)
  have hz : z ∈ adjointCentralizer (K := ℝ) (t • v) := by
    change z ∈ (adjointCentralizer (K := ℝ) (t • v)).toSubmodule
    rw [htop]
    exact Submodule.mem_top
  have hb : t • ⁅(y : L), (z : L)⁆ = 0 := by
    have h := congrArg Subtype.val ((mem_adjointCentralizer_iff (K := ℝ) (t • v) z).mp hz)
    change ⁅t • (y : L), (z : L)⁆ = 0 at h
    rwa [smul_lie] at h
  exact (smul_eq_zero.mp hb).resolve_left ht

/-- A real toral subalgebra of ambient rank dimension is the centralizer
    of its minimum-Engel element. That element is regular. -/
theorem minimumEngelElement_regular_of_isToral_of_finrank_eq_rank (H : LieSubalgebra ℝ L)
    (hH : IsToralLieSubalgebra H) (hdim : finrank ℝ H = LieAlgebra.rank ℝ L) :
    LieAlgebra.IsRegular ℝ (minimumEngelElement H : L) ∧
      adjointCentralizer (K := ℝ) (minimumEngelElement H : L) = H := by
  let x := minimumEngelElement H
  let s := (x : L)
  let C := adjointCentralizer (K := ℝ) s
  have hs : (ad ℝ L s).IsSemisimple := hH.2 x
  have hHC : H.toSubmodule ≤ C.toSubmodule :=
    fun y hy => congrArg Subtype.val (hH.1 x ⟨y, hy⟩)
  let i := H.toSubmodule.inclusion hHC
  have hi (y : H) : i y ∈ center ℝ C := by
    intro z
    apply Subtype.ext
    change ⁅(z : L), (y : L)⁆ = 0
    rw [← lie_skew, lie_eq_zero_minimumEngelElement H hH y z, neg_zero]
  let j := i.codRestrict (center ℝ C).toSubmodule hi
  have hj : Injective j := by
    intro y z hyz
    apply Subtype.ext
    exact congrArg (fun w : center ℝ C => (w.val : L)) hyz
  have hRank := lieRank_adjointCentralizer hs
  have hZdim : LieAlgebra.rank ℝ C ≤ finrank ℝ (center ℝ C) := by
    rw [hRank, ← hdim]
    exact LinearMap.finrank_le_finrank_of_injective hj
  obtain ⟨u, hu⟩ := LieAlgebra.exists_isRegular ℝ C
  have hUdim := (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℝ u).mp hu
  have hZU : (center ℝ C).toSubmodule ≤ (engel ℝ u).toSubmodule := fun z hz =>
    (mem_engel_iff ℝ u z).mpr ⟨1, by rw [pow_one]; exact hz u⟩
  have hUeq : (center ℝ C).toSubmodule = (engel ℝ u).toSubmodule :=
    Submodule.eq_of_le_of_finrank_le hZU (hUdim.le.trans hZdim)
  have huZ : u ∈ center ℝ C := by
    change u ∈ (center ℝ C).toSubmodule
    rw [hUeq]
    exact self_mem_engel ℝ u
  have hUtop : (engel ℝ u).toSubmodule = ⊤ := by
    apply top_unique
    intro z _
    exact (mem_engel_iff ℝ u z).mpr ⟨1, by
      rw [pow_one, show ad ℝ C u z = ⁅u, z⁆ from rfl, ← lie_skew,
        show ⁅z, u⁆ = 0 from huZ z, neg_zero]⟩
  have hCdim : finrank ℝ C = LieAlgebra.rank ℝ C := by
    change finrank ℝ ((engel ℝ u).toSubmodule) = _ at hUdim
    rwa [hUtop, finrank_top] at hUdim
  have hC : C = H := (LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le hHC (by
      change finrank ℝ C ≤ finrank ℝ H
      rw [hCdim, hRank, hdim]))).symm
  refine ⟨(LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℝ s).mpr ?_, hC⟩
  rw [engel_eq_adjointCentralizer_of_isSemisimple hs]
  change finrank ℝ C = LieAlgebra.rank ℝ L
  rw [hC, hdim]

/-- A real toral subalgebra of ambient rank dimension is Cartan. -/
theorem isCartanSubalgebra_of_isToral_of_finrank_eq_rank (H : LieSubalgebra ℝ L)
    (hH : IsToralLieSubalgebra H) (hdim : finrank ℝ H = LieAlgebra.rank ℝ L) :
    H.IsCartanSubalgebra := by
  obtain ⟨hreg, hC⟩ := minimumEngelElement_regular_of_isToral_of_finrank_eq_rank H hH hdim
  have h := isCartanSubalgebra_engel_of_isRegular hreg
  rwa [engel_eq_adjointCentralizer_of_isSemisimple (hH.2 (minimumEngelElement H)), hC] at h

end Langlands.Archimedean
