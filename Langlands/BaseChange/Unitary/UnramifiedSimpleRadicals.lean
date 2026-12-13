import Langlands.BaseChange.Unitary.UnramifiedRootIntersections
import Langlands.BaseChange.Unitary.PrincipalSeriesBruhatJacquet
import Langlands.BaseChange.Unitary.SimilitudeRootSigns

/-! # The simple wall kernel and the two radical inclusions -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)
  {i : Fin R.count} {s : B.WeylRepresentative}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Mono D.splitInclusion.hom.hom.left := D.isMaximalSplitTorus_splitInclusion.1.mono

variable (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
  (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
    M.borelMap)

include hP in
theorem cell_eq (n : B.WeylRepresentative) :
    B.cellRadical n.element = B.borel.U ⊓ D.contracting (R.actLattice n.classOf (D.lattice ν)) := by
  ext g
  rw [B.mem_cellRadical, Subgroup.mem_inf, D.mem_contracting_action, D.contracting_positive ν hP]

include hν hP in
theorem intertwining_eq (n : B.WeylRepresentative) :
    B.intertwiningRadical n = B.borel.U ⊓ D.contracting (-R.actLattice n.classOf (D.lattice ν)) := by
  ext g
  rw [BorelData.intertwiningRadical, Subgroup.mem_inf, Subgroup.mem_inf, ← map_neg,
    D.mem_contracting_action, D.contracting_negative ν hν hP]
  simp

include hν hP in
theorem cell_conj (hi : i ∈ R.simple) (hs : s.classOf = R.reflection i)
    (hs' : s.classOf⁻¹ = s.classOf) {x y : G} (hx : x ∈ B.borel.U)
    (hy : y ∈ B.cellRadical s.element) : x * y * x⁻¹ ∈ B.cellRadical s.element := by
  obtain ⟨z, hz, hp⟩ := D.exists_simple_wall hi
  have hz' (j) : 0 ≤ R.root j z := by
    by_cases h : j = i
    · rw [h, hz]
    · exact (hp j h).le
  have hpos := D.regularPositive_of_borel ν hν hP
  have hspos (j) : 0 < R.root j (R.actLattice s.classOf (D.lattice ν)) ↔ j ≠ i := by
    have he := (R.inversion_sign hpos s.classOf j).2
    rw [hs', hs, D.inversions_simple hi, Finset.mem_singleton] at he
    rw [hs]
    exact he.symm
  have he : B.cellRadical s.element = D.contracting z := by
    rw [D.cell_eq ν hP]
    apply le_antisymm
    · exact D.intersection_le ν hν hP _ _ fun j hj => hp j ((hspos j).mp hj)
    · refine le_inf ?_ (D.wall_le ν hν hP hz' _ fun j hj =>
        (hspos j).mpr (by rintro rfl; omega))
      rw [← D.contracting_positive ν hP]
      exact D.wall_le ν hν hP hz' _ fun j _ => hpos j
  rw [he] at hy ⊢
  exact D.wall_conj ν hν hP hz' hx hy

include hν hP in
theorem length_inclusions (hi : i ∈ R.simple) (hs : s.classOf = R.reflection i)
    (hs' : s.classOf⁻¹ = s.classOf) (v : B.WeylRepresentative) (hv : i ∉ R.inversions v.classOf⁻¹) :
    (∀ x ∈ B.intertwiningRadical s,
        ((s.element : G) * v.element)⁻¹ * x * ((s.element : G) * v.element) ∈ B.opposite) ∧
    (∀ y ∈ B.intertwiningRadical v, (s.element : G) * y * (s.element : G)⁻¹ ∈ B.borel.U) := by
  have hp := D.regularPositive_of_borel ν hν hP
  have hvp := (R.inversion_sign hp v.classOf⁻¹ i).2.mp hv
  rw [inv_inv] at hvp
  have he := D.inversions_simple hi
  rw [← hs] at he
  constructor
  · intro x hx
    let n : B.WeylRepresentative := ⟨s.element * v.element, B.level.subgroup.mul_mem s.mem_level v.mem_level⟩
    have hn : n.classOf = s.classOf * v.classOf := QuotientGroup.mk_mul _ _ _
    change (n.element : G)⁻¹ * x * n.element ∈ B.opposite
    rw [← D.contracting_negative ν hν hP, ← D.mem_contracting_action n, hn, map_neg, R.actLattice_mul]
    rw [D.intertwining_eq ν hν hP] at hx
    refine D.intersection_le ν hν hP _ _ ?_ hx
    intro j hj
    rw [map_neg, neg_pos] at hj ⊢
    have h := (R.inversion_sign hp s.classOf j).1
    rw [he, Finset.mem_singleton, hs'] at h
    rw [h.mpr hj, hs]
    exact (R.root_reflection i _).trans_lt (neg_neg_of_pos hvp)
  · intro y hy
    let n : B.WeylRepresentative := ⟨s.element⁻¹, B.level.subgroup.inv_mem s.mem_level⟩
    have hn : n.classOf = s.classOf⁻¹ := QuotientGroup.mk_inv _ _
    suffices h : (n.element : G)⁻¹ * y * n.element ∈ B.borel.U by simpa [n] using h
    rw [← D.contracting_positive ν hP, ← D.mem_contracting_action n, hn]
    rw [D.intertwining_eq ν hν hP] at hy
    refine D.intersection_le ν hν hP _ _ ?_ hy
    intro j hj
    apply (R.inversion_sign hp s.classOf j).2.mp
    rw [he, Finset.mem_singleton]
    rintro rfl
    rw [map_neg] at hj
    omega

include hν hP in
theorem factor_cell (n : B.WeylRepresentative) (u : B.borel.U) :
    ∃ x : B.intertwiningRadical n, (u : G) * (x : G)⁻¹ ∈ B.cellRadical n.element := by
  obtain ⟨r, _, he⟩ := D.lift_representative n
  let χ := CommGroupScheme.groupHom ν ≫ D.splitInclusion
  have hU (x : G) : x ∈ B.borel.U ↔ M.points.symm x ∈ RationalPoint.unipotent χ := by
    rw [← D.contracting_positive ν hP, D.mem_contracting, D.lattice.symm_apply_apply]
  have hV (x : G) : x ∈ B.opposite ↔ M.points.symm x ∈
      RationalPoint.unipotent (Dynamic.oppositeCocharacter χ) := by
    rw [← D.contracting_negative ν hν hP, D.mem_contracting, map_neg, D.lattice.symm_apply_apply,
      groupHom_neg_comp_eq_oppositeCocharacter]
  have hZ := genericCentralizer k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion ν hν
  let : Smooth M.group.X.hom := M.reductive.smooth
  have hf := hasUnipotentWeylFactorization_of_oppositeCell D.splitInclusion ν oppositeCellStatement hZ
  obtain ⟨y, z, h, hy, hz⟩ := hf r ⟨_, (hU _).mp (B.borel.U.inv_mem u.property)⟩
  have hY : M.points y ∈ B.intertwiningRadical n := by
    refine ⟨(hU _).mpr (by rw [M.points.symm_apply_apply]; exact y.property), ?_⟩
    change (n.element : G)⁻¹ * M.points y * ((n.element : G)⁻¹)⁻¹ ∈ B.opposite
    rw [hV, inv_inv, ← he, map_mul, map_mul, map_inv, M.points.symm_apply_apply,
      M.points.symm_apply_apply]
    exact hy
  have hx : (u : G) * M.points y = (M.points z : G)⁻¹ := by
    change M.points.symm (u : G)⁻¹ = (y : rationalPoints M.group) * z at h
    have heq := congrArg M.points h
    rw [M.points.apply_symm_apply, map_mul] at heq
    calc
      _ = ((M.points y * M.points z)⁻¹) * M.points y := by rw [← heq, inv_inv]
      _ = _ := by group
  refine ⟨⟨_, (B.intertwiningRadical n).inv_mem hY⟩, ?_⟩
  rw [B.mem_cellRadical, inv_inv]
  refine ⟨B.borel.U.mul_mem u.property hY.1, ?_⟩
  rw [hx, hU, ← he, map_mul, map_mul, map_inv, map_inv, M.points.symm_apply_apply,
    M.points.symm_apply_apply]
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using (RationalPoint.unipotent χ).inv_mem hz

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel
