import Langlands.Algebra.WeylCompleteReducibility
import Mathlib.LinearAlgebra.Projection

/-! # The central projection of a Lie algebra with central radical -/

noncomputable section

namespace Langlands.Algebra

open LieAlgebra Module

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] [HasCentralRadical k L]

local notation "Z" => (center k L : Submodule k L)
local notation "D" => (derivedSeries k L 1 : Submodule k L)
local notation "B" => killingForm k L

/-- The Killing radical is the center when the solvable radical is central. -/
theorem killingOrthogonal_top_eq_center : (B).orthogonal ⊤ = Z := by
  have h : LieIdeal.killingCompl k L ⊤ = center k L := by
    apply le_antisymm _ WeylCompleteReducibility.center_le_killingCompl_top
    rw [← HasCentralRadical.radical_eq_center]
    exact killingCompl_top_le_radical k L
  calc
    (B).orthogonal ⊤ = (LieIdeal.killingCompl k L ⊤).toSubmodule := by simp
    _ = Z := congrArg (fun J : LieIdeal k L ↦ J.toSubmodule) h

/-- Orthogonality to all commutators forces orthogonality to the entire Lie
algebra when the radical is central. -/
theorem killingOrthogonal_derived_eq_center : (B).orthogonal D = Z := by
  rw [← killingOrthogonal_top_eq_center (k := k) (L := L)]
  refine le_antisymm (fun x hx ↦ ?_) ((B).orthogonal_le le_top)
  have hbracket (y : L) : ⁅x, y⁆ ∈ Z := by
    rw [← killingOrthogonal_top_eq_center]
    intro z _
    rw [LieModule.traceForm_comm k L L z, LieModule.traceForm_apply_lie_apply,
      LieModule.traceForm_comm k L L x]
    apply hx
    rw [coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨y, z, rfl⟩
  intro y _
  have hcomp : (ad k L y).comp (ad k L x) = 0 := by
    ext z
    exact (LieModule.mem_maxTrivSubmodule k L L ⁅x, z⁆).mp (hbracket z) y
  rw [killingForm_apply_apply, hcomp, map_zero]

/-- The center and the derived ideal are complementary in a finite-dimensional
Lie algebra with central radical over a field of characteristic zero. -/
theorem isCompl_center_derived : IsCompl Z D := by
  have hsemisimple (z : L) (hz : z ∈ center k L) :
      (LieModule.toEnd k L L z).IsSemisimple := by
    have hz0 : LieModule.toEnd k L L z = 0 := by
      ext y
      change ⁅z, y⁆ = 0
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k L L z).mp hz y, neg_zero]
    rw [hz0]
    exact Module.End.isSemisimple_zero
  obtain ⟨Q, hQ⟩ := WeylCompleteReducibility.exists_isCompl (M := L) hsemisimple (center k L)
  have hQ' : IsCompl Z (Q : Submodule k L) := LieSubmodule.isCompl_toSubmodule.mpr hQ
  have hDQ : D ≤ (Q : Submodule k L) := by
    rw [coe_derivedSeries_one_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, v, rfl⟩
    have hv : v ∈ Z ⊔ (Q : Submodule k L) := hQ'.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    rw [lie_add, (LieModule.mem_maxTrivSubmodule k L L z).mp hz u, zero_add]
    exact Q.lie_mem hw
  have hdisjoint : Disjoint Z D := hQ'.disjoint.mono_right hDQ
  have hdim := (B).finrank_add_finrank_orthogonal (LieModule.traceForm_isSymm k L L).isRefl D
  rw [killingOrthogonal_derived_eq_center, killingOrthogonal_top_eq_center,
    hdisjoint.symm.eq_bot, finrank_bot, add_zero, add_comm] at hdim
  exact (Submodule.isCompl_iff_disjoint _ _ hdim.ge).mpr hdisjoint

/-- The projection onto the center along the derived ideal. -/
def centerDerivedProjection : L →ₗ[k] Z :=
  (Z).projectionOnto D isCompl_center_derived

@[simp] theorem centerDerivedProjection_apply_center (z : Z) :
    centerDerivedProjection (z : L) = z :=
  Submodule.projectionOnto_apply_left isCompl_center_derived z

@[simp] theorem centerDerivedProjection_apply_eq_zero_iff (x : L) :
    centerDerivedProjection (k := k) x = 0 ↔ x ∈ D :=
  Submodule.projectionOnto_apply_eq_zero_iff isCompl_center_derived

/-- A Lie algebra automorphism fixing the center pointwise preserves the
central projection. -/
theorem centerDerivedProjection_apply_equiv (e : L ≃ₗ⁅k⁆ L)
    (he : ∀ z ∈ Z, e z = z) (x : L) :
    centerDerivedProjection (k := k) (e x) = centerDerivedProjection x := by
  have hx : x ∈ Z ⊔ D :=
    (isCompl_center_derived (k := k) (L := L)).sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
  have hy' : e y ∈ D := by
    apply LieIdeal.derivedSeries_map_le (f := e.toLieHom) 1
    exact LieIdeal.mem_map (f := e.toLieHom) hy
  simp only [map_add, he z hz,
    (centerDerivedProjection_apply_eq_zero_iff (k := k) _).mpr hy,
    (centerDerivedProjection_apply_eq_zero_iff (k := k) _).mpr hy']

end Langlands.Algebra
