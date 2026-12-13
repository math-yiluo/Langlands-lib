import Langlands.BaseChange.Unitary.UnramifiedSimpleCellGeometryProof
import Langlands.GroupScheme.Rational.OppositeIntersectionRootInclusions
import Langlands.GroupScheme.Rational.RadicalContractionParabolicContainment
import Langlands.GroupScheme.Rational.RootSignUnipotentInclusion

/-! # Contracting groups and coordinate root tests -/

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

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Smooth M.group.X.hom := M.reductive.smooth
private local instance : Mono D.splitInclusion.hom.hom.left := D.isMaximalSplitTorus_splitInclusion.1.mono

def contracting (x : T.Lattice) : Subgroup G :=
  (RationalPoint.unipotent (CommGroupScheme.groupHom (D.lattice.symm x) ≫ D.splitInclusion)).map
    M.points.toMonoidHom

theorem mem_contracting (x : T.Lattice) (g : G) :
    g ∈ D.contracting x ↔ M.points.symm g ∈ RationalPoint.unipotent
      (CommGroupScheme.groupHom (D.lattice.symm x) ≫ D.splitInclusion) :=
  Subgroup.mem_map_equiv

theorem lift_representative (n : B.WeylRepresentative) :
    ∃ r : normalizerPoints D.splitInclusion,
      D.relativeWeylEquiv (QuotientGroup.mk r) = n.classOf ∧ M.points r = n.element := by
  have h := D.relativeWeylEquiv.apply_symm_apply n.classOf
  rw [BorelData.WeylRepresentative.classOf, relativeWeylEquiv, QuotientGroup.congr_symm,
    QuotientGroup.congr_mk] at h
  exact ⟨_, h, M.points.apply_symm_apply _⟩

theorem mem_contracting_action (n : B.WeylRepresentative) (x : T.Lattice) (g : G) :
    g ∈ D.contracting (R.actLattice n.classOf x) ↔
      (n.element : G)⁻¹ * g * n.element ∈ D.contracting x := by
  obtain ⟨r, hr, he⟩ := D.lift_representative n
  obtain ⟨ν, rfl⟩ := D.lattice.surjective x
  have hw : R.actLattice n.classOf (D.lattice ν) =
      D.lattice (cocharacterAut (normalizingAut D.splitInclusion r) ν) := by
    rw [← hr]
    exact D.lattice_action (QuotientGroup.mk r) ν
  rw [hw, D.mem_contracting, D.mem_contracting, D.lattice.symm_apply_apply,
    D.lattice.symm_apply_apply, groupHom_cocharacterAut_comp, ← he, map_mul, map_mul, map_inv,
    M.points.symm_apply_apply]
  exact mem_unipotent_conjugate_iff_inv_conj _ _ _

variable (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
  (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
    M.borelMap)

include hP in
theorem contracting_positive : D.contracting (D.lattice ν) = B.borel.U := by
  unfold contracting RationalPoint.unipotent
  rw [D.lattice.symm_apply_apply, ← (D.represents_unipotent ν hP).2]
  exact M.radical_eq

include hν hP in
theorem contracting_negative : D.contracting (-D.lattice ν) = B.opposite := by
  unfold contracting RationalPoint.unipotent
  rw [map_neg, D.lattice.symm_apply_apply, groupHom_neg_comp_eq_oppositeCocharacter,
    ← (D.represents_opposite_unipotent ν hν hP).2]
  exact D.opposite_eq

include hν hP in
private theorem index_sign {α : characterLattice D.split} (ha : α ∈ relativeRoots D.splitInclusion)
    (hp : 0 < latticePairing D.split α ν) :
    ∃ i, ∀ x : T.Lattice, 0 < latticePairing D.split α (D.lattice.symm x) ↔ 0 < R.root i x := by
  have hb := (D.mem_borelSplitRoots_iff ν hν hP α).mpr ⟨ha, hp⟩
  rcases (D.positiveRoots_complete _).mp hb with ⟨i, hi⟩ | ⟨i, _, _, hi⟩
  · refine ⟨i, fun x => ?_⟩
    rw [hi, ← D.pairing, D.lattice.apply_symm_apply]
  · refine ⟨i, fun x => ?_⟩
    have he := D.pairing i (D.lattice.symm x)
    rw [D.lattice.apply_symm_apply, ← hi, two_nsmul, map_add, LinearMap.add_apply] at he
    omega

include hν hP in
theorem intersection_le (x y : T.Lattice)
    (h : ∀ i, 0 < R.root i x → 0 < R.root i y) :
    B.borel.U ⊓ D.contracting x ≤ D.contracting y := by
  have hz := genericCentralizer k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion ν hν
  have hh := unipotent_neg_inf_unipotent_le D.isSplitTorus_split D.splitInclusion
    (-(D.lattice.symm x)) ν (D.lattice.symm y)
    (hz.le.trans (torusCentralizer_le_dynamicCentralizer _ _)) (by
      intro α ha hn hp
      obtain ⟨i, hi⟩ := D.index_sign ν hν hP ha hp
      rw [map_neg, neg_neg_iff_pos] at hn
      exact (hi y).mpr (h i ((hi x).mp hn)))
  rw [neg_neg] at hh
  intro g hg
  obtain ⟨hg, hx⟩ := Subgroup.mem_inf.mp hg
  rw [← D.contracting_positive ν hP, D.mem_contracting, D.lattice.symm_apply_apply] at hg
  rw [D.mem_contracting] at hx ⊢
  exact hh _ ⟨hx, hg⟩

include hν hP in
private theorem wall_sign {z : T.Lattice} (hz : ∀ i, 0 ≤ R.root i z)
    {α : characterLattice D.split} (ha : α ∈ relativeRoots D.splitInclusion)
    (hp : 0 < latticePairing D.split α (D.lattice.symm z)) :
    0 < latticePairing D.split α ν := by
  rcases lt_or_gt_of_ne (hν α ha) with hn | hn
  · have hneg := relativeRootNegation k M.group M.reductive D.split D.splitInclusion
      D.isMaximalSplitTorus_splitInclusion α ha
    obtain ⟨i, hi⟩ := D.index_sign ν hν hP hneg (by simpa using hn)
    have he := (hi (-z)).mp (by simpa using hp)
    rw [map_neg] at he
    exact False.elim ((hz i).not_gt (neg_pos.mp he))
  · exact hn

include hν hP in
theorem wall_le {z : T.Lattice} (hz : ∀ i, 0 ≤ R.root i z) (y : T.Lattice)
    (h : ∀ i, 0 < R.root i z → 0 < R.root i y) :
    D.contracting z ≤ D.contracting y := by
  have hu := Dynamic.unipotent_le_of_positive_rootSigns D.isSplitTorus_split D.splitInclusion
    (D.lattice.symm z) (D.lattice.symm y) (by
      intro α ha hp
      obtain ⟨i, hi⟩ := D.index_sign ν hν hP ha (D.wall_sign ν hν hP hz ha hp)
      exact (hi y).mpr (h i ((hi z).mp hp)))
  intro x hx
  rw [D.mem_contracting] at hx ⊢
  exact hu _ hx

include hν hP in
theorem wall_conj {z : T.Lattice} (hz : ∀ i, 0 ≤ R.root i z)
    {x y : G} (hx : x ∈ B.borel.U) (hy : y ∈ D.contracting z) :
    x * y * x⁻¹ ∈ D.contracting z := by
  let : ConnectedSpace M.group.X.left := M.reductive.connectedSpace
  have hu := Dynamic.unipotent_le_of_positive_rootSigns D.isSplitTorus_split D.splitInclusion
    (D.lattice.symm z) ν (fun _ => D.wall_sign ν hν hP hz)
  have hp := Dynamic.parabolic_le_of_unipotent_le_of_root_negation D.isSplitTorus_split
    D.splitInclusion _ _ (relativeRootNegation k M.group M.reductive D.split D.splitInclusion
      D.isMaximalSplitTorus_splitInclusion) hu
  rw [← D.contracting_positive ν hP, D.mem_contracting, D.lattice.symm_apply_apply] at hx
  rw [D.mem_contracting] at hy ⊢
  rw [map_mul, map_mul, map_inv]
  exact Dynamic.conj_mem_unipotent _ (hp _ (Dynamic.unipotent_le_parabolic _ _ hx)) hy

include hν hP in
theorem opposite_disjoint : B.borel.U ⊓ B.opposite = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨hx, hy⟩ := Subgroup.mem_inf.mp hx
  rw [← D.contracting_positive ν hP, D.mem_contracting, D.lattice.symm_apply_apply] at hx
  rw [← D.contracting_negative ν hν hP, D.mem_contracting, map_neg, D.lattice.symm_apply_apply,
    groupHom_neg_comp_eq_oppositeCocharacter] at hy
  rw [Subgroup.mem_bot]
  apply M.points.symm.injective
  rw [map_one]
  let χ := CommGroupScheme.groupHom ν ≫ D.splitInclusion
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  have he := Dynamic.opposite_unipotent_inf_parabolic χ
  exact he.le _ ⟨hy, Dynamic.unipotent_le_parabolic χ _ hx⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel
