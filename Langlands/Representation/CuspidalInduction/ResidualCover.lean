import Langlands.Representation.CuspidalInduction.LayerRadical
import Langlands.Representation.CuspidalInduction.LayerSize
import Langlands.Representation.CuspidalInduction.RationalPairs

/-! Residual parabolics use their scheme radicals over the residue field. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open CuspidalInduction.Cover

variable {x : D.ReducedBuilding} {M : GroupScheme (Spec (CommRingCat.of 𝓀[F]))}
    (red : weak h x 0 →* rationalPoints M)

structure ReductiveReduction : Prop where
  reductive : IsConnectedReductive M
  finite : Finite (rationalPoints M)
  onto : Function.Surjective red
  ker : red.ker = (strict h x 0).subgroupOf (weak h x 0)
  radical : ∀ B ∈ radicals (ProperPair M), ∃ y : D.ReducedBuilding,
    x ≠ y ∧ Incident red B (strict h y 0)

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {q : E →* rationalPoints G} (ext : Extension q)
    (j : At (strict h) q 0)

def zeroLifts :
    letI := upper_normal h j x
    Set (Subgroup (((weak h x 0).comap q) ⧸ strictInPreimage j.restrict x (weak h x 0))) :=
  letI := upper_normal h j x
  {B | ∃ U ∈ radicals (ProperPair M), ∃ y : D.ReducedBuilding,
    x ≠ y ∧ Incident red U (strict h y 0) ∧ B = residualLift j.restrict x (weak h x 0) y}

include ext in
theorem residual_cover (data : ReductiveReduction h red) :
    letI := upper_normal h j x
    let H := weak h x 0
    let N := strictInPreimage j.restrict x H
    let a := QuotientGroup.mk' N
    Finite ((H.comap q) ⧸ N) ∧
    ∃ d : ((H.comap q) ⧸ N) →* rationalPoints M,
      d.comp a = red.comp (SectionAt.down q H) ∧
      CentralExact (a.comp (kernelIn q H)) d ∧
      (∀ B ∈ zeroLifts h red j, B ⊓ d.ker = ⊥) ∧
      (fun B => Subgroup.map d B) '' zeroLifts h red j = radicals (ProperPair M) := by
  let _ := upper_normal h j x
  let H := weak h x 0
  obtain ⟨d,eq,ex⟩ := central_layer ext j.restrict x H red data.onto data.ker
  refine ⟨(finite_cover h ext j x).1,d,eq,ex,?_,?_⟩
  · rintro _ ⟨U,_,y,_,hy,rfl⟩
    exact (residual_isomorphism j.restrict x red data.onto data.ker d eq hy).2
  ext U
  constructor
  · rintro ⟨_,⟨B,hb,y,_,hy,rfl⟩,rfl⟩
    change (residualLift j.restrict x (weak h x 0) y).map d ∈ _
    rw [(residual_isomorphism j.restrict x red data.onto data.ker d eq hy).1]
    exact hb
  intro hu
  obtain ⟨y,ne,hy⟩ := data.radical U hu
  exact ⟨_,⟨U,hu,y,ne,hy,rfl⟩,(residual_isomorphism j.restrict x red data.onto data.ker d eq hy).1⟩

end CuspidalInduction.RootMotion.Actual
