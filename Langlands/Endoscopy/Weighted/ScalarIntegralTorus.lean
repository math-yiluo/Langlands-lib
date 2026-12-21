import Langlands.Endoscopy.Weighted.ScalarCovering
import Langlands.Endoscopy.Weighted.LocalLieFamily
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.GroupScheme.Torus.FieldPointMaximality
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.IntegralModel.TorusModelFibrewiseMaximal
import Langlands.GroupScheme.IntegralModel.SplitTorusBoundedPoints

/-! # Integral Levi tori and local charts after extension of the ground field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} {j : T.toGrp ⟶ M}
  {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I} (C : LocalLevi π ρ S)

/-- The pinned torus of the Levi is a maximal torus of the ambient group. -/
theorem LocalLevi.maximal : IsMaximalTorus (T := C.P.torus) (C.P.inclusion ≫ C.i) := by
  let : IsAffine C.P.torus.toGrp.X.left := isAffine_of_isAffineHom C.P.torus.toGrp.X.hom
  let : Flat (algebraBaseMap F (SeparableClosure F)) :=
    (fieldExtension_fpqc F (SeparableClosure F)).2.1
  let : Surjective (algebraBaseMap F (SeparableClosure F)) :=
    (fieldExtension_fpqc F (SeparableClosure F)).1
  apply IsMaximalTorus.of_baseChange (K := SeparableClosure F)
    (IsClosedSubgroup.of_baseChange_of_isAffine _ C.closed)
  rw [C.commutes, Functor.map_comp]
  let b := algebraBaseMap F (SeparableClosure F)
  exact IsMaximalTorus.iso_comp (T' := (CommGroupScheme.baseChange b).obj C.P.torus)
    (T := (CommGroupScheme.baseChange b).obj C.Q.torus)
    ((GroupScheme.baseChange b).mapIso (CommGroupScheme.groupIso C.torus))
    C.Q.isMaximalTorus

/-- Recover the integral torus model and its morphism from the integral local data. -/
theorem LocalLevi.integralLeviTorus (h : C.Integral) :
    Nonempty (IntegralLeviTorus C.B C.i C.P.inclusion) := by
  obtain ⟨T₀, j₀, hT₀, _, _, t, ht⟩ := h.torus
  have := hT₀.smooth
  let N : IntegralModel ↥𝒪[F] F C.P.torus.toGrp :=
    { group := T₀.toGrp
      affine := hT₀.isAffineHom
      genericIso := CommGroupScheme.groupIso t }
  exact ⟨N, hT₀, ⟨j₀, ht⟩, C.maximal⟩

/-- Over the reductive ambient model, the integral torus is a closed subgroup
and a maximal torus on the special fibre. -/
theorem IntegralLeviTorus.special (E : IntegralLeviTorus B i j) (hB : IsReductive B.group) :
    ∃ (T₀ : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (j₀ : T₀.toGrp ⟶ B.group),
      RelativeTorus.IsTorus T₀.toGrp ∧ IsClosedSubgroup j₀ ∧
      IsMaximalTorus (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj T₀)
        ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j₀) ∧
      ∃ t : (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T₀ ≅ T,
        (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j₀ ≫ B.genericIso.hom =
          CommGroupScheme.groupHom t.hom ≫ j ≫ i := by
  have := E.N.isCommMonObj_group
  have := hB.smooth
  obtain ⟨hc, hm⟩ := E.incl.isClosedSubgroup_isFibrewiseMaximalTorus hB E.maximal E.torus.isReductive
  refine ⟨{ toGrp := E.N.group }, E.incl.hom, E.torus, hc,
    hm.fieldPoint (Spec.algebraMap ↥𝒪[F] 𝓀[F]), ?_⟩
  exact ⟨IntegralModel.SplitTorusClosure.commIsoOfGroupIso E.N.genericIso, E.incl.generic_comm⟩

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra F K]
    [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
    [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]

local notation "bc" => GroupScheme.baseChange (Spec.algebraMap F K)

/-- Pull the integral torus and its model morphism back along the valuation ring map. -/
def IntegralLeviTorus.baseChange [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (E : IntegralLeviTorus B i j) :
    IntegralLeviTorus (T := (CommGroupScheme.baseChange (Spec.algebraMap F K)).obj T)
      (B.baseChange ↥𝒪[K] K) ((bc).map i) ((bc).map j) where
  N := E.N.baseChange ↥𝒪[K] K
  torus := E.torus.baseChange (Spec.algebraMap ↥𝒪[F] ↥𝒪[K])
  incl := ⟨(GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] ↥𝒪[K])).map E.incl.hom, by
    rw [← Functor.map_comp]
    exact E.N.baseChangeGenericIso_naturality ↥𝒪[K] K B E.incl⟩
  maximal := by
    rw [← Functor.map_comp]
    exact (maximalTorusBaseChange F K G T (j ≫ i) E.maximal.1 E.maximal.2.1).mp E.maximal

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Reductivity of the extended local model. -/
theorem LocalLevi.reductive_baseChange : IsReductive (C.B.baseChange ↥𝒪[K] K).group :=
  (C.B.isReductive_of_reductive_localField C.redG C.special).baseChange
    (Spec.algebraMap ↥𝒪[F] ↥𝒪[K])

/-- All upper parabolic charts exist. Only one lower parabolic is used. -/
theorem LocalLevi.charts_baseChange [Algebra.IsAlgebraic F K] (h : C.Integral) :
    Nonempty (LocalParabolics (C.B.baseChange ↥𝒪[K] K) ((bc).map C.i)) := by
  obtain ⟨E⟩ := C.integralLeviTorus h
  let p := C.parabolics.chart 0
  have hp : IsRationalParabolicWithLevi C.i (SubgroupFunctor.range p.p) :=
    ⟨_, p.p, p.l, p.parabolic, p.levi, p.inclusion, rfl⟩
  have hG := C.redG.baseChange_of_algebraicExtension (K := K)
  exact (E.baseChange K).charts hG ((C.reductive_baseChange K).isConnectedReductive_algebraMap 𝓀[K])
    (ScalarParabolics.ascent C.redG hG hp)

end Langlands.Endoscopy.Weighted
