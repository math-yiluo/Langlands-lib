import Langlands.BaseChange.Unitary.RationalBorelCellTopology
import Langlands.Group.TitsRankOneIndex
import Langlands.Group.TitsSystemEquiv
import Langlands.GroupScheme.Rational.BruhatOpenCellProof
import Langlands.GroupScheme.Rational.GenericCentralizerProof
import Langlands.GroupScheme.Rational.RelativeTitsSystemProof
import Langlands.GroupScheme.Rational.StandardParabolicEndpointsProof

/-! # The two cells of a rank-one parabolic -/

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open Langlands.GroupScheme Langlands.Group.TitsSystem
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}

private theorem simple_cell_of_tits [IsTopologicalGroup G] {W : Type u} [Group W]
    {N : Subgroup G} {π : N →* W} {S : Set W}
    (h : Langlands.Group.IsTitsSystem B.borel.P N π S)
    (r : N) (hs : π r ∈ S) (n : B.WeylRepresentative) (he : (r : G) = n.element)
    (hfac : ∀ u ∈ B.borel.U, ∃ y ∈ B.intertwiningRadical n, ∃ z : G,
      u = y * z ∧ (n.element : G)⁻¹ * z * n.element ∈ B.borel.U)
    (hl : IsLocallyClosed (Set.range (fun p : B.borel.P × B.intertwiningRadical n =>
      (p.1 : G) * (n.element : G)⁻¹ * (p.2 : G)))) :
    let f := fun p : B.borel.P × B.intertwiningRadical n =>
      (p.1 : G) * (n.element : G)⁻¹ * (p.2 : G)
    Disjoint (B.borel.P : Set G) (Set.range f) ∧
      IsClosed ((B.borel.P : Set G) ∪ Set.range f) := by
  intro f
  have hr : Set.range f = cell B.borel.P π (π r) := by
    have hinv : π r⁻¹ = π r := (map_inv π r).trans (h.inv_eq hs)
    ext g
    have hc := mem_cell_iff (g := g) h.ker_eq.le r⁻¹
    rw [hinv, Subgroup.coe_inv, he] at hc
    rw [hc]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, p.1.property, _, B.borel.U_le_P p.2.property.1, rfl⟩
    · rintro ⟨b, hb, c, hc', rfl⟩
      change c ∈ (B.borel.P : Set G) at hc'
      rw [B.borel.product_eq] at hc'
      obtain ⟨m, hm, u, hu, rfl⟩ := hc'
      obtain ⟨y, hy, z, hz, hz'⟩ := hfac u⁻¹ (B.borel.U.inv_mem hu)
      have hm' := (Subgroup.mem_normalizer_iff''.mp n.element.property m).mp hm
      let a := (n.element : G)
      refine ⟨(⟨b * (a⁻¹ * m * a) * (a⁻¹ * z * a)⁻¹, B.borel.P.mul_mem
        (B.borel.P.mul_mem hb (B.borel.M_le_P hm'))
        (B.borel.P.inv_mem (B.borel.U_le_P hz'))⟩,
        ⟨y⁻¹, (B.intertwiningRadical n).inv_mem hy⟩), ?_⟩
      change b * (a⁻¹ * m * a) * (a⁻¹ * z * a)⁻¹ * a⁻¹ * y⁻¹ = b * a⁻¹ * (m * u)
      rw [show u = (y * z)⁻¹ by rw [← hz, inv_inv]]
      group
  have hd : Disjoint (B.borel.P : Set G) (Set.range f) := by
    rw [hr, ← h.cell_one]
    exact Set.disjoint_left.mpr fun _ hb hg => h.ne_one _ hs (h.eq_of_mem_cell hg hb)
  refine ⟨hd, ?_⟩
  let Q := h.standardParabolicSubgroup (Set.singleton_subset_iff.mpr hs)
  have hQ : (B.borel.P : Set G) ∪ Set.range f = Q := by
    rw [hr]
    ext g
    exact (h.mem_standardParabolic_singleton_iff hs g).symm
  let x := f (1, 1)
  have hx : x ∈ Set.range f := ⟨_, rfl⟩
  have hn : x ∈ (B.borel.P : Set G)ᶜ := fun hP => Set.disjoint_left.mp hd hP hx
  rw [hQ]
  apply Q.isClosed_of_isLocallyClosedAt (x := x)
  · change x ∈ (Q : Set G)
    rw [← hQ]
    exact Or.inr hx
  apply (hl.isLocallyClosedAt hx).congr
  rw [← hQ]
  filter_upwards [B.borel.closed_P.isOpen_compl.mem_nhds hn] with g hg
  exact propext ⟨Or.inr, fun h => h.resolve_left hg⟩

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Mono D.splitInclusion.hom.hom.left := D.isMaximalSplitTorus_splitInclusion.1.mono

variable (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
  (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
    M.borelMap) (r : normalizerPoints D.splitInclusion) (n : B.WeylRepresentative)
  (he : M.points r = n.element)

include hν hP he in
private theorem factor_radical [IsTopologicalGroup G] :
    ∀ u ∈ B.borel.U, ∃ y ∈ B.intertwiningRadical n, ∃ z : G,
      u = y * z ∧ (n.element : G)⁻¹ * z * n.element ∈ B.borel.U := by
  let χ := CommGroupScheme.groupHom ν ≫ D.splitInclusion
  have hU : (RationalPoint.unipotent χ).map M.points.toMonoidHom = B.borel.U := by
    unfold RationalPoint.unipotent χ
    rw [← (D.represents_unipotent ν hP).2]
    exact M.radical_eq
  have hV : (RationalPoint.unipotent (Dynamic.oppositeCocharacter χ)).map
      M.points.toMonoidHom = B.opposite := by
    unfold RationalPoint.unipotent χ
    rw [← (D.represents_opposite_unipotent ν hν hP).2]
    exact D.opposite_eq
  have hZ := genericCentralizer k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion ν hν
  let : Smooth M.group.X.hom := M.reductive.smooth
  have hf := hasUnipotentWeylFactorization_of_oppositeCell D.splitInclusion ν oppositeCellStatement hZ
  intro u hu
  rw [← hU] at hu
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, z, h, hy, hz⟩ := hf r ⟨x, hx⟩
  refine ⟨M.points y, ⟨?_, ?_⟩, M.points z, ?_, ?_⟩
  · rw [← hU]
    exact ⟨y, y.property, rfl⟩
  · change (n.element : G)⁻¹ * M.points y * ((n.element : G)⁻¹)⁻¹ ∈ B.opposite
    rw [← hV, inv_inv]
    refine ⟨_, hy, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, he]
  · change x = (y : rationalPoints M.group) * z at h
    exact (congrArg M.points h).trans (map_mul M.points _ _)
  · rw [← hU]
    refine ⟨_, hz, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, he]

include hν hP he in
/-- The cell and its closure for a representative of a simple relative reflection. -/
theorem simple_cell_of_lift [IsTopologicalGroup G]
    (hs : QuotientGroup.mk r ∈ simpleRelativeReflections D.splitInclusion ν) :
    let f := fun p : B.borel.P × B.intertwiningRadical n =>
      (p.1 : G) * (n.element : G)⁻¹ * (p.2 : G)
    IsEmbedding f ∧ Disjoint (B.borel.P : Set G) (Set.range f) ∧
      IsClosed ((B.borel.P : Set G) ∪ Set.range f) := by
  have ht := (relativeTitsSystem k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion ν hν).isTitsSystem
  have hb : (standardParabolicPoints D.splitInclusion ν ∅).map M.points.toMonoidHom =
      B.borel.P := by
    rw [standardParabolicPoints, (standardParabolicEndpoints k M.group M.reductive D.split
      D.splitInclusion D.isMaximalSplitTorus_splitInclusion ν hν).1, ← hP.2]
    exact M.borel_eq
  have ht' := isTitsSystem_equiv M.points _ _ rfl _ _ ht
  rw [hb] at ht'
  have hc := D.intertwining_cell_topology n
  refine ⟨hc.1, simple_cell_of_tits ht' (equivNormalizer M.points _ _ rfl r) ?_ n he
    (D.factor_radical ν hν hP r n he) hc.2⟩
  rw [equivProjection_apply]
  exact hs

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel
