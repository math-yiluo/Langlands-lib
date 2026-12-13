import Langlands.BaseChange.Unitary.RationalBorelOppositeDynamics
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OpenCellPoints

/-! # Topology of intertwining cells -/

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

private theorem transport_openCellMap {H : Type u} [Group H] [TopologicalSpace H]
    (e : H ≃* G) (he : IsHomeomorph e) {P V : Subgroup H}
    (ho : IsOpenEmbedding (openCellMap (P := P) (V := V))) :
    IsOpenEmbedding (openCellMap (P := P.map e.toMonoidHom) (V := V.map e.toMonoidHom)) := by
  let E : H ≃ₜ G :=
    { toEquiv := e.toEquiv
      continuous_toFun := he.continuous
      continuous_invFun := (e.toEquiv.isHomeomorph_iff.mp he).2 }
  let r (S : Subgroup H) (x : S.map e.toMonoidHom) : S := ⟨e.symm x, by
    obtain ⟨y, hy, hxy⟩ := x.property
    change e y = (x : G) at hxy
    rw [← hxy, e.symm_apply_apply]
    exact hy⟩
  have hr (S : Subgroup H) : IsOpenEmbedding (r S) := by
    apply IsEmbedding.isOpenEmbedding_of_surjective
    · exact (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
        (E.symm.isEmbedding.comp IsEmbedding.subtypeVal)
    · intro y
      exact ⟨⟨e y, y, y.property, rfl⟩, Subtype.ext (e.symm_apply_apply y)⟩
  have h := E.isOpenEmbedding.comp (ho.comp ((hr P).prodMap (hr V)))
  convert h using 1
  ext x
  change (x.1 : G) * (x.2 : G)⁻¹ = e (e.symm x.1 * (e.symm x.2)⁻¹)
  rw [map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply]

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

include D in
/-- The given point Borel and opposite radical form an open cell. -/
theorem isOpenEmbedding_borel_opposite :
    IsOpenEmbedding (openCellMap (P := B.borel.P) (V := B.opposite)) := by
  let := IsTopologicalAddGroup.rightUniformSpace k
  have := isUniformAddGroup_of_addCommGroup (G := k)
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : Smooth M.group.X.hom := M.reductive.smooth
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  obtain ⟨ν, hν, hP⟩ := D.exists_borelCocharacter
  have hV := D.represents_opposite_unipotent ν hν hP
  let χ := CommGroupScheme.groupHom ν ≫ D.splitInclusion
  have h := isOpenEmbedding_openCellMap_rationalPoint k M.group χ
  let X := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  change IsOpenEmbedding (openCellMap (P := (Dynamic.parabolic χ).carrier X)
    (V := (Dynamic.unipotent (Dynamic.oppositeCocharacter χ)).carrier X)) at h
  dsimp only [χ] at h
  rw [← hP.2, ← hV.2] at h
  rw [← M.borel_eq, ← D.opposite_eq]
  exact transport_openCellMap M.points M.topology h

include D in
/-- The integral coordinates are a closed subspace of a translate of the open cell. -/
theorem intertwining_cell_topology [IsTopologicalGroup G] (n : B.WeylRepresentative) :
    let cell := fun p : B.borel.P × B.intertwiningRadical n =>
      (p.1 : G) * (n.element : G)⁻¹ * (p.2 : G)
    IsEmbedding cell ∧ IsLocallyClosed (Set.range cell) := by
  let a := (n.element : G)⁻¹
  let j (x : B.intertwiningRadical n) : B.opposite :=
    ⟨(a * (x : G) * a⁻¹)⁻¹, B.opposite.inv_mem x.property.2⟩
  have hj : IsClosedEmbedding j := by
    apply B.closed_opposite.isClosedEmbedding_subtypeVal.of_comp_iff.mp
    exact (Homeomorph.inv G).isClosedEmbedding.comp ((Homeomorph.mulRight a⁻¹).isClosedEmbedding.comp
      ((Homeomorph.mulLeft a).isClosedEmbedding.comp
        (B.isClosed_intertwiningRadical n).isClosedEmbedding_subtypeVal))
  let i := Prod.map (id : B.borel.P → B.borel.P) j
  have hi : IsClosedEmbedding i := (Homeomorph.refl _).isClosedEmbedding.prodMap hj
  let f := (Homeomorph.mulRight a) ∘ openCellMap (P := B.borel.P) (V := B.opposite)
  have hf : IsOpenEmbedding f := (Homeomorph.mulRight a).isOpenEmbedding.comp
    D.isOpenEmbedding_borel_opposite
  intro cell
  have hc : cell = f ∘ i := by
    funext x
    change (x.1 : G) * a * (x.2 : G) = (x.1 : G) * ((a * (x.2 : G) * a⁻¹)⁻¹)⁻¹ * a
    simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  rw [hc, Set.range_comp]
  exact ⟨hf.isEmbedding.comp hi.isEmbedding, hi.isClosed_range.isLocallyClosed.image
    hf.isEmbedding.isInducing hf.isOpen_range.isLocallyClosed⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel
