import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryLevi
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjection
import Langlands.GroupScheme.Torus.RelativeQuotient

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme

universe u

variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J}

namespace Auxiliary

/-- If the differential of the twisted adjoint action at `P` has no nontrivial Jordan block
for the eigenvalue one, then the projection induces a smooth surjection from the identity
component of a model of the twisted centralizer of `P` onto the identity component of a model
of the twisted centralizer of its projection. -/
theorem exists_smooth_surjective_identityComponent [CharZero F] (E : Auxiliary θ φ)
    [IsAffineHom J.X.hom] (P : rationalPoints J)
    (hss : ∀ X : Additive (lieKernel J F),
      (LinearMap.id - adjointDifferential φ P : Module.End F (Additive (lieKernel J F)))
        ((LinearMap.id - adjointDifferential φ P : Module.End F (Additive (lieKernel J F))) X) = 0 →
        (LinearMap.id - adjointDifferential φ P : Module.End F (Additive (lieKernel J F))) X = 0)
    (ZJ : GroupScheme (Spec (CommRingCat.of F))) [Smooth ZJ.X.hom] [IsAffineHom ZJ.X.hom]
    (iJ : ZJ ⟶ J)
    (hrepJ : (endomorphismFixedSubgroup (adjointAt φ P).hom).IsRepresentedBy iJ)
    (Z : GroupScheme (Spec (CommRingCat.of F))) [Smooth Z.X.hom] [IsAffineHom Z.X.hom]
    (i : Z ⟶ H)
    (hi : (endomorphismFixedSubgroup (adjointAt θ (E.project P)).hom).IsRepresentedBy i) :
    ∃ ρ0 : identityComponent ZJ ⟶ identityComponent Z,
      Smooth ρ0.hom.hom.left ∧ Surjective ρ0.hom.hom.left := by
  have hJ := E.upstairs.isConnectedReductive
  have hH := E.downstairs.isConnectedReductive
  have : Smooth J.X.hom := hJ.smooth
  have : Smooth H.X.hom := hH.smooth
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have hfixJ : iJ ≫ (adjointAt φ P).hom = iJ :=
    (range_le_endomorphismFixedSubgroup_iff _ iJ).mp hrepJ.2.le
  have hle : SubgroupFunctor.range (iJ ≫ E.π) ≤
      endomorphismFixedSubgroup (adjointAt θ (E.project P)).hom := by
    rw [range_le_endomorphismFixedSubgroup_iff, Category.assoc, ← E.adjointAt_hom_comp_π,
      ← Category.assoc, hfixJ]
  let ρ : ZJ ⟶ Z := SubgroupFunctor.IsRepresentedBy.liftOfLE hi (iJ ≫ E.π) hle
  have hρ : ρ ≫ i = iJ ≫ E.π := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp hi _ _
  let ρ0 := IdentityComponent.map ρ
  have hρ0 : ρ0 ≫ identityComponentι Z = identityComponentι ZJ ≫ ρ :=
    IdentityComponent.map_identityComponentι ρ
  have : Mono i.hom.hom := hi.1
  have : Mono iJ.hom.hom := hrepJ.1
  have : Mono (identityComponentι Z ≫ i).hom.hom := by
    rw [Grp.comp_hom_hom]; infer_instance
  have : IsClosedImmersion E.i.hom.hom.left := E.closed
  have : Mono E.i.hom.hom := Over.mono_of_mono_left _
  -- The projection is smooth, since its kernel is a torus.
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have hπs : Smooth E.π.hom.hom.left :=
    E.quotient.smooth_of_smooth_kernel ⟨inferInstance, rfl⟩ E.induced.isTorus.smooth
  -- The differential of the restriction to identity components is surjective.
  have hdiff : Function.Surjective (Lie.targetMapLinear ρ0 F) := by
    intro Yb
    set D := LinearMap.id - adjointDifferential φ P with hD
    let Y := Lie.targetMapLinear (identityComponentι Z ≫ i) F Yb
    have hY : Y ∈ LinearMap.ker (LinearMap.id - adjointDifferential θ (E.project P)) := by
      rw [fixedTangent H θ (E.project P) Z i hi]
      exact ⟨Yb, rfl⟩
    obtain ⟨X, hX⟩ := Lie.targetMapLinear_surjective_of_smooth E.π F hπs Y
    have hcomm : ∀ V, Lie.targetMapLinear E.π F (adjointDifferential φ P V) =
        adjointDifferential θ (E.project P) (Lie.targetMapLinear E.π F V) := by
      intro V
      rw [adjointDifferential, adjointDifferential, ← targetMapLinear_comp_apply,
        E.adjointAt_hom_comp_π, targetMapLinear_comp_apply]
    have hDX : D X ∈ LinearMap.ker (Lie.targetMapLinear E.π F) := by
      rw [LinearMap.mem_ker, hD, LinearMap.sub_apply, map_sub, LinearMap.id_apply, hcomm, hX]
      have := LinearMap.mem_ker.mp hY
      rwa [LinearMap.sub_apply, LinearMap.id_apply] at this
    rw [← lie_range_kernelι_eq_ker_targetMapLinear, E.quotient.2.2.2,
      SubgroupFunctor.lie_eq_range _ _ E.i ⟨inferInstance, rfl⟩] at hDX
    obtain ⟨c, hc⟩ := hDX
    have hDD : D (D X) = 0 := by
      rw [← hc, hD, LinearMap.sub_apply, LinearMap.id_apply, adjointDifferential,
        ← targetMapLinear_comp_apply, E.i_comp_adjointAt_hom, sub_self]
    have hX0 : X ∈ neutralTangent iJ := by
      rw [← fixedTangent J φ P ZJ iJ hrepJ]
      exact hss X hDD
    obtain ⟨Xb, hXb⟩ := hX0
    refine ⟨Xb, Lie.targetMapLinear_injective (identityComponentι Z ≫ i) F ?_⟩
    rw [← targetMapLinear_comp_apply, ← Category.assoc, hρ0, Category.assoc, hρ,
      ← Category.assoc, targetMapLinear_comp_apply, hXb, hX]
  obtain ⟨hsm, hsurj⟩ := Lie.smoothSurjectiveOfSurjectiveDifferential F _ _ inferInstance
    inferInstance inferInstance inferInstance inferInstance ρ0 hdiff
  exact ⟨ρ0, hsm, hsurj⟩

end Auxiliary

/-- For an auxiliary central extension and a strongly regular point `p` upstairs, the identity
component of every smooth affine model of the twisted centralizer of the projected point is a
torus: it is a smooth homomorphic image of the identity component of the twisted centralizer
of `p`, which is a torus. -/
theorem auxiliaryTorus : AuxiliaryTorusStatement.{u} := by
  intro F _ _ H J θ φ E p Q
  obtain ⟨R⟩ := p.property
  have hJ := E.upstairs.isConnectedReductive
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  obtain ⟨ρ0, hsm, hsurj⟩ := E.exists_smooth_surjective_identityComponent p.val
    (sub_adjointDifferential_of_twistedSemisimple hJ E.innerUp R.semisimple)
    R.Z R.i R.represents Q.Z Q.i Q.represents
  exact IsTorus.of_fppfHom R.torus ρ0

end Langlands.Endoscopy.SimultaneousTransfer
