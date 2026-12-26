import Langlands.Endoscopy.Weighted.LocalFaceModel
import Langlands.Endoscopy.Weighted.LocalParabolicFactor
import Langlands.GroupScheme.IntegralModel.DynamicCentralizer
import Langlands.GroupScheme.IntegralModel.LocalReductivity
import Langlands.GroupScheme.Reductive.SimplyConnectedCentralizerDerived
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # A reductive integral model of the Levi containing the common torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLevi
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard RationalLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    (C : LocalLevi π ρ S)

/-- A reductive integral Levi inside the ambient model, equipped with an
extension of the pinned torus inclusion from a torus over the integers. -/
structure ToralModel where
  levi : IntegralModel ↥𝒪[F] F C.M
  reductive : IsReductive levi.group
  inclusion : levi.Hom C.B C.i
  closed : IsClosedSubgroup inclusion.hom
  torus : IntegralModel ↥𝒪[F] F C.P.torus.toGrp
  relative : RelativeTorus.IsTorus torus.group
  map : torus.Hom levi C.P.inclusion

/-- The centralizer of an integral chamber direction realizes the required
Levi. The common torus factors through it already over the valuation ring. -/
theorem exists_toralModel (h : C.Integral) : Nonempty C.ToralModel := by
  obtain ⟨T, j, hT, -, -, t, ht⟩ := h.torus
  let : Smooth T.toGrp.X.hom := hT.smooth
  let N : IntegralModel ↥𝒪[F] F C.P.torus.toGrp :=
    { group := T.toGrp
      affine := hT.isAffineHom
      genericIso :=
        { hom := CommGroupScheme.groupHom t.hom
          inv := CommGroupScheme.groupHom t.inv
          hom_inv_id := congrArg Additive.toMul t.hom_inv_id
          inv_hom_id := congrArg Additive.toMul t.inv_hom_id } }
  obtain ⟨τ, hτ⟩ := IntegralModel.torusModelCocharacter F C.P.torus.toGrp N hT
    (CommGroupScheme.groupHom (C.chartVector 0))
  let χ := τ ≫ j
  have hχ : C.B.genericCocharacter χ = C.torusMap (C.chartVector 0) := by
    rw [IntegralModel.genericCocharacter, show χ = τ ≫ j from rfl,
      Dynamic.baseChangeCocharacter_comp, Category.assoc, ht, ← Category.assoc, hτ, torusMap]
  have hrep := (C.centralizer_iff _).mpr (C.chart_zeros 0)
  rw [← hχ] at hrep
  have hi : IsClosedSubgroup C.i := Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ hrep
  have hgen : SubgroupFunctor.range (C.i ≫ C.B.genericIso.inv) =
      Dynamic.centralizer (Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ) :=
    (hrep.comp_iso C.B.genericIso.symm).2.trans
      (Dynamic.centralizer_eq_comap_of_iso _ C.B.genericIso).symm
  have hred := C.B.isReductive_of_reductive_localField C.redG C.special
  let : Smooth C.B.group.X.hom := hred.smooth
  let : IsAffine C.B.group.X.left := isAffine_of_isAffineHom C.B.group.X.hom
  let M := IntegralModel.DynamicCentralizer.model C.B χ C.i hi hgen
  let φ := IntegralModel.DynamicCentralizer.inclusion C.B χ C.i hi hgen
  have hφ : IsClosedSubgroup φ.hom :=
    IntegralModel.DynamicCentralizer.isClosedSubgroup_inclusion C.B χ C.i hi hgen
  have hr : (Dynamic.centralizer χ).IsRepresentedBy φ.hom :=
    Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hM : IsReductive M.group := by
    rw [← torusCentralizer_gm_eq_dynamicCentralizer] at hr
    exact isReductive_splitTorusCentralizer_overRing χ isSplitTorus_gm _ hr hred hφ
      (Dynamic.smooth_affineCentralizer_overRing χ inferInstance)
  let u : N.group ⟶ M.group := Dynamic.torusFactor j τ hr
  have hu : u ≫ φ.hom = j := Dynamic.torusFactor_comp j τ hr
  refine ⟨⟨M, hM, φ, hφ, N, hT, u, ?_⟩⟩
  apply hrep.hom_ext
  rw [Category.assoc, ← φ.generic_comm, ← Category.assoc, ← Functor.map_comp, hu, ht,
    Category.assoc]

namespace ToralModel
variable {C} (A : C.ToralModel)

/-- Integrality in this Levi is detected by the ambient Lie lattice. -/
theorem mem_lattice_iff (x : Space C.M) :
    x ∈ RationalLie.lattice A.levi ↔ Lie.targetMapLinear C.i F x ∈ RationalLie.lattice C.B :=
  A.inclusion.mem_lieLattice_iff A.closed ((GenericLie.equiv ↥𝒪[F] C.M).symm x)

end ToralModel
end Langlands.Endoscopy.Weighted.LocalLevi
