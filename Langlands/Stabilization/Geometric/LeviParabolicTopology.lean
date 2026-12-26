import Langlands.Stabilization.Geometric.LeviHeightSubgroup
import Langlands.Stabilization.Geometric.LeviParabolicSubgroups
import Mathlib.Algebra.Group.Graph
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # The Levi projection on the central height domain -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison Langlands.Aubert.General
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.GlobalLeviEmbedding.RationalParabolic

attribute [local instance] Component.pointTopology GeometricTests.partTopology
  GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact

/-- For closed factors in a locally compact second countable group, continuity of
an internal semidirect projection follows from its closed graph. -/
theorem continuous_of_closed_factors {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    {P M U : Subgroup H} (d : IsSemidirectDecomposition P M U)
    (hp : IsClosed (P : Set H)) (hm : IsClosed (M : Set H)) (hu : IsClosed (U : Set H)) :
    Continuous d.projection := by
  have hP : LocallyCompactSpace P := hp.locallyCompactSpace
  have sP : SigmaCompactSpace P := hp.sigmaCompactSpace
  have sM : SigmaCompactSpace M := hm.sigmaCompactSpace
  have hgraph : IsClosed (d.projection.graph : Set (P × M)) := by
    have e : (d.projection.graph : Set (P × M)) =
        (fun a : P × M => a.2.val⁻¹ * a.1.val) ⁻¹' (U : Set H) :=
      Set.ext fun a => (d.projection_eq_iff a.1 a.2)
    rw [e]
    exact hu.preimage ((continuous_subtype_val.comp continuous_snd).inv.mul
      (continuous_subtype_val.comp continuous_fst))
  have : SigmaCompactSpace d.projection.graph := hgraph.sigmaCompactSpace
  let r := (MonoidHom.fst P M).comp d.projection.graph.subtype
  have hr : Function.Surjective r := fun x => ⟨⟨(x,d.projection x),rfl⟩,rfl⟩
  have hc : Continuous r := continuous_fst.comp continuous_subtype_val
  apply ((r.isOpenMap_of_sigmaCompact hr hc).isQuotientMap hc hr).continuous_iff.mpr
  have e : d.projection ∘ r = fun a : d.projection.graph => a.val.2 :=
    funext fun a => MonoidHom.mem_graph.mp a.property
  rw [e]
  exact continuous_snd.comp continuous_subtype_val

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {m : GlobalLeviEmbedding M G} {i : M.Index}
    (R : m.RationalParabolic i) (Z : GlobalCentralTorus G) (V : Finset (Place F))

/-- Identify coefficient points with the specified local components. -/
def localize (M : GlobalKGroup F) (V : Finset (Place F)) (i : M.Index) :
    Points V (M.component i).G ≃* M.ComponentPoints V (M.indices V i) :=
  MulEquiv.piCongrRight fun v : V =>
    (baseChangeCoeffEquiv F (AtPlace F v.val) (M.component i).G).symm.trans
      (rationalPoints.mapEquiv ((M.localization v.val).component i).iso)

theorem componentMap_localize (m : GlobalLeviEmbedding M G) (i : M.Index)
    (x : Points V (M.component i).G) :
    m.componentMap V i (localize M V i x) = G.coefficientHom V (m.index i) (m.map i) x := by
  funext v
  let y := (baseChangeCoeffEquiv F (AtPlace F v.val) (M.component i).G).symm (x v)
  have e : rationalPoints.map (m.atComponent i v.val)
      (rationalPoints.map ((M.localization v.val).component i).iso.hom y) =
      rationalPoints.map ((G.localization v.val).component (m.index i)).iso.hom
        (rationalPoints.map ((GroupScheme.baseChange (baseMap F (AtPlace F v.val))).map
          (m.map i)) y) := by
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      m.atComponent_eq i v.val]
  refine e.trans (congrArg (rationalPoints.map _) ?_)
  apply (baseChangeCoeffEquiv F (AtPlace F v.val) (G.component (m.index i)).G).injective
  rw [baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply]
  simp only [MulEquiv.apply_symm_apply]

theorem leviGroup_eq (m : GlobalLeviEmbedding M G) (i : M.Index) :
    leviGroup m i Z V = m.ambientLevi Z V i := by
  have eq : (G.coefficientHom V (m.index i) (m.map i)).range = (m.componentMap V i).range := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,componentMap_localize V m i x⟩
    · rintro ⟨b,rfl⟩
      obtain ⟨x,rfl⟩ := (localize M V i).surjective b
      exact ⟨x,(componentMap_localize V m i x).symm⟩
  unfold leviGroup ambientLevi
  rw [eq]

theorem closed_parabolicGroup : IsClosed (R.parabolicGroup Z V : Set (height (m := m) i Z V)) := by
  let (v : ↥V) : TopologicalSpace (R.P.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
    R.P.affinePointsTopologicalSpace _
  exact (R.closed_parabolic V).isClosed_range.preimage continuous_subtype_val

theorem closed_radicalGroup : IsClosed (R.radicalGroup Z V : Set (height (m := m) i Z V)) := by
  let (v : ↥V) : TopologicalSpace (R.U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
    R.U.affinePointsTopologicalSpace _
  have : IsAffineHom R.P.X.hom := R.levi.isAffineHom
  have : IsClosedImmersion R.j.hom.hom.left := R.radical.1.isClosedSubgroup
  have : IsClosedImmersion R.p.hom.hom.left := R.parabolic.isClosedSubgroup
  have : IsAffineHom R.U.X.hom := by
    have ha : IsAffineHom (R.j.hom.hom.left ≫ R.P.X.hom) := inferInstance
    simpa only [Over.w] using ha
  have : IsAffine R.U.X.left := isAffine_of_isAffineHom R.U.X.hom
  have : IsClosedImmersion (R.j ≫ R.p).hom.hom.left := by
    change IsClosedImmersion (R.j.hom.hom.left ≫ R.p.hom.hom.left)
    infer_instance
  exact (G.closed_coefficientHom V (m.index i) (R.j ≫ R.p)).isClosed_range.preimage
    continuous_subtype_val

variable (h : UnipotentRadicalCellsStatement.{u})
    (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)

include h hv

theorem decomposition : IsSemidirectDecomposition (R.parabolicGroup Z V)
    (m.ambientLevi Z V i) (R.radicalGroup Z V) := by
  rw [← leviGroup_eq]
  exact R.semidirect Z V h hv

theorem continuous_projection : Continuous (R.decomposition Z V h hv).projection :=
  continuous_of_closed_factors _ (R.closed_parabolicGroup Z V) (m.closed_ambientLevi Z V i)
    (R.closed_radicalGroup Z V)

theorem radical_image : Set.range (G.coefficientImage V (m.index i) (R.j ≫ R.p)) =
    Set.range (fun a : R.radicalGroup Z V => a.val.val) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨⟨_,R.radical_mem Z V h hv a⟩,⟨a,rfl⟩⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact a.property

end Langlands.Stabilization.Geometric.GlobalLeviEmbedding.RationalParabolic
