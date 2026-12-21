import Langlands.GroupScheme.RelativeIdentityComponent.SmoothExistenceProof
import Langlands.GroupScheme.RelativeIdentityComponent.GeometricallyConnected
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange
import Langlands.GroupScheme.RelativeIdentityComponentMap
import Langlands.GroupScheme.RelativeIdentityComponentFiberComparison
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.CentralIsogeny.FpqcReflection
import Langlands.GroupScheme.Lie.SurjectiveDifferentialProof
import Langlands.GroupScheme.KernelMonomorphism
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement

/-! # Smooth homomorphisms onto the relative identity component -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RelativeIdentityComponent
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {S : Scheme.{u}} {K J : CommGroupScheme S}

/-- The neutral open of a commutative group scheme, with its smoothness
and geometric connectedness over the base. -/
structure NeutralModel (J : CommGroupScheme S) where
  group : CommGroupScheme S
  inclusion : group ⟶ J
  neutral : IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom inclusion)
  smooth : Smooth group.X.hom
  connected : GeometricallyConnected group.X.hom

namespace NeutralModel

attribute [instance] smooth connected

theorem nonempty (J : CommGroupScheme S) [Smooth J.X.hom] : Nonempty (NeutralModel J) := by
  obtain ⟨H, j, hj, hs, hc⟩ := smoothExistence S J.toGrp inferInstance
  have : IsOpenImmersion j.hom.hom.left := hj.isOpenImmersion
  let L : CommGroupScheme S := { toGrp := H, comm := isCommMonObj_of_mono j }
  exact ⟨⟨L, Additive.ofMul j, hj, hs, hc⟩⟩

/-- One choice of the neutral open, for a smooth commutative group. -/
def ofSmooth (J : CommGroupScheme S) [Smooth J.X.hom] : NeutralModel J :=
  (nonempty J).some

variable (B : NeutralModel J)

instance open_inclusion : IsOpenImmersion (CommGroupScheme.groupHom B.inclusion).hom.hom.left :=
  B.neutral.isOpenImmersion

/-- The neutral open of an affine group is affine on each residue fibre. -/
theorem affine_fiber [IsAffineHom J.X.hom] (s : S) :
    IsAffineHom (residueFiber B.group.toGrp s).X.hom := by
  let b := S.fromSpecResidueField s
  let i := (GroupScheme.baseChange b).map (CommGroupScheme.groupHom B.inclusion)
  have : IsClosedImmersion i.hom.hom.left := (B.neutral.baseChange b).isClosedImmersion_of_field
  have : IsAffineHom (residueFiber J.toGrp s).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd J.X.hom b))
  rw [← Over.w i.hom.hom]
  change IsAffineHom (i.hom.hom.left ≫ (residueFiber J.toGrp s).X.hom)
  infer_instance

variable (q : K ⟶ J) [GeometricallyConnected K.X.hom]

theorem exists_factor : ∃ p : K ⟶ B.group, p ≫ B.inclusion = q := by
  have h := isRelativeIdentityComponent_id_of_geometricallyConnected K.toGrp
  obtain ⟨p, hp⟩ := h.exists_comp_eq B.neutral (CommGroupScheme.groupHom q)
  rw [Category.id_comp] at hp
  exact ⟨Additive.ofMul p, congrArg Additive.ofMul hp⟩

/-- Factor a map from a group with connected geometric fibres. -/
def factor : K ⟶ B.group := (B.exists_factor q).choose

@[reassoc] theorem factor_inclusion : B.factor q ≫ B.inclusion = q :=
  (B.exists_factor q).choose_spec

variable (hq : Smooth (CommGroupScheme.groupHom q).hom.hom.left)

include hq in
theorem factor_smooth : Smooth (CommGroupScheme.groupHom (B.factor q)).hom.hom.left := by
  let p := (CommGroupScheme.groupHom (B.factor q)).hom.hom.left
  let i := (CommGroupScheme.groupHom B.inclusion).hom.hom.left
  have hp : p ≫ i = (CommGroupScheme.groupHom q).hom.hom.left :=
    congrArg (fun h => (CommGroupScheme.groupHom h).hom.hom.left) (B.factor_inclusion q)
  have h : IsPullback p (𝟙 _) i (CommGroupScheme.groupHom q).hom.hom.left :=
    IsPullback.of_vert_isIso_mono ⟨by rw [hp, Category.id_comp]⟩
  exact MorphismProperty.of_isPullback h.flip hq

variable [Smooth K.X.hom] [IsAffineHom J.X.hom]

include hq in
/-- The factor is surjective, checked over the residue field of each base point. -/
theorem factor_surjective : Surjective (CommGroupScheme.groupHom (B.factor q)).hom.hom.left := by
  let p := CommGroupScheme.groupHom (B.factor q)
  constructor
  intro y
  let s := B.group.X.hom y
  let b := S.fromSpecResidueField s
  let H := residueFiber K.toGrp s
  let L := residueFiber B.group.toGrp s
  let f : H ⟶ L := (GroupScheme.baseChange b).map p
  have : Smooth H.X.hom := inferInstanceAs (Smooth (pullback.snd K.X.hom b))
  have : Smooth L.X.hom := inferInstanceAs (Smooth (pullback.snd B.group.X.hom b))
  have : IsAffineHom L.X.hom := B.affine_fiber s
  have : GeometricallyConnected L.X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd B.group.X.hom b))
  have : ConnectedSpace L.X.left := GeometricallyConnected.connectedSpace_of_subsingleton L.X.hom
  have hf : Smooth f.hom.hom.left := MorphismProperty.of_isPullback
    (baseChange_map_isPullback b p).flip (B.factor_smooth q hq)
  have hs := GroupScheme.Lie.surjective_of_smooth_of_connected f hf
  have hy : y ∈ Set.range (B.group.X.hom.fiberι s) := by rw [Scheme.Hom.range_fiberι]; exact rfl
  obtain ⟨z, hz⟩ := hy
  have hr : z ∈ Set.range (residueFiberPoint B.group.toGrp p.hom.hom s).left := hs.1 z
  rw [range_residueFiberPoint, Set.mem_preimage, hz] at hr
  exact hr

include hq in
/-- Restricting the target to the neutral open gives the fppf quotient by
the full kernel of the original homomorphism. -/
theorem factor_quotient :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι (CommGroupScheme.groupHom q)))
      (CommGroupScheme.groupHom (B.factor q)) := by
  have := B.factor_smooth q hq
  refine ⟨inferInstance, B.factor_surjective q hq, inferInstance, ?_⟩
  have h := range_kernelι_comp_mono (CommGroupScheme.groupHom (B.factor q))
    (CommGroupScheme.groupHom B.inclusion)
  have hw : CommGroupScheme.groupHom (B.factor q) ≫ CommGroupScheme.groupHom B.inclusion =
      CommGroupScheme.groupHom q := congrArg CommGroupScheme.groupHom (B.factor_inclusion q)
  rw [hw] at h
  exact h.symm

end NeutralModel
end Langlands.Ngo.Hitchin
