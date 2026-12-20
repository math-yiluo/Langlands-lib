import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionBasic
import Langlands.GroupScheme.Lie.SurjectiveDifferentialProof
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.CentralIsogeny.CenterTangentQuotient
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.Torus.Geometry
import Langlands.AlgebraicGeometry.SurjectiveReducedEpi
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme

universe u

section General

variable {F : Type u} [Field F]

/-- The differential of a composite is the composite of the differentials. -/
theorem targetMapLinear_comp_apply {E H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom E.X.hom] [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (f : E ⟶ H) (g : H ⟶ G) (x : Additive (lieKernel E F)) :
    Lie.targetMapLinear (f ≫ g) F x = Lie.targetMapLinear g F (Lie.targetMapLinear f F x) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change x.toMul.val ≫ (f ≫ g).hom.hom = (x.toMul.val ≫ f.hom.hom) ≫ g.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

/-- A surjective homomorphism of group schemes over a field lifts a rational point after
an epimorphic change of test object. -/
theorem exists_epi_lift_of_surjective {A B : GroupScheme (Spec (CommRingCat.of F))}
    (f : A ⟶ B) [Surjective f.hom.hom.left]
    (z : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ B.X) :
    ∃ (T : Over (Spec (CommRingCat.of F))) (q : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F))))
      (w : T ⟶ A.X), Epi q ∧ w ≫ f.hom.hom = q ≫ z := by
  let T : Over (Spec (CommRingCat.of F)) := Over.mk (pullback.fst z.left f.hom.hom.left)
  let q : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F))) :=
    Over.homMk (pullback.fst z.left f.hom.hom.left) (by simp [T])
  have hw : pullback.snd z.left f.hom.hom.left ≫ A.X.hom = T.hom := by
    have h1 : A.X.hom = f.hom.hom.left ≫ B.X.hom := (Over.w f.hom.hom).symm
    have h2 : z.left ≫ B.X.hom = 𝟙 _ := Over.w z
    rw [h1, ← Category.assoc, ← pullback.condition, Category.assoc, h2, Category.comp_id]
    rfl
  let w : T ⟶ A.X := Over.homMk (pullback.snd z.left f.hom.hom.left) hw
  have : Surjective q.left := by
    change Surjective (pullback.fst z.left f.hom.hom.left)
    infer_instance
  have : IsReduced (Over.mk (𝟙 (Spec (CommRingCat.of F)))).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of F)))
  refine ⟨T, q, w, Langlands.AlgebraicGeometry.SurjectiveReducedEpi.over_epi_of_surjective q, ?_⟩
  apply Over.OverMorphism.ext
  exact pullback.condition.symm

end General

variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J}

namespace Auxiliary

/-- If the differential of the twisted adjoint action at `P` has no nontrivial Jordan block
for the eigenvalue one, then every rational lift of a point of the connected centralizer of
the projected point fixes `P`. -/
theorem fixes_of_semisimple [CharZero F] (E : Auxiliary θ φ) [IsAffineHom J.X.hom]
    (P : rationalPoints J)
    (hss : ∀ X : Additive (lieKernel J F),
      (LinearMap.id - adjointDifferential φ P : Module.End F (Additive (lieKernel J F)))
        ((LinearMap.id - adjointDifferential φ P : Module.End F (Additive (lieKernel J F))) X) = 0 →
        (LinearMap.id - adjointDifferential φ P : Module.End F (Additive (lieKernel J F))) X = 0)
    (Z : GroupScheme (Spec (CommRingCat.of F))) [Smooth Z.X.hom] [IsAffineHom Z.X.hom]
    (i : Z ⟶ H)
    (hi : (endomorphismFixedSubgroup (adjointAt θ (E.project P)).hom).IsRepresentedBy i)
    (x : rationalPoints J) (hx : E.project x ∈ neutralPoints i) :
    (rationalTwist φ).conj x P = P := by
  have hJ := E.upstairs.isConnectedReductive
  have hH := E.downstairs.isConnectedReductive
  have : Smooth J.X.hom := hJ.smooth
  have : Smooth H.X.hom := hH.smooth
  have : IsAffineHom H.X.hom := hH.isAffineHom
  obtain ⟨ZJ, hsJ, haJ, iJ, hrepJ, -⟩ := exists_smooth_fixedModel J (adjointAt φ P).hom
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
  obtain ⟨-, hsurj⟩ := Lie.smoothSurjectiveOfSurjectiveDifferential F _ _ inferInstance
    inferInstance inferInstance inferInstance inferInstance ρ0 hdiff
  -- Lift the point of the identity component and compare in the fibres of the projection.
  obtain ⟨z0, hz0⟩ := hx
  obtain ⟨T, q, w, hq, hw⟩ := exists_epi_lift_of_surjective ρ0 z0
  let xT : T ⟶ J.X := q ≫ x
  let w' : T ⟶ J.X := w ≫ (identityComponentι ZJ ≫ iJ).hom.hom
  have hfib : xT ≫ E.π.hom.hom = w' ≫ E.π.hom.hom := by
    have h1 : z0 ≫ (identityComponentι Z ≫ i).hom.hom = x ≫ E.π.hom.hom := hz0
    have key : (identityComponentι ZJ ≫ iJ) ≫ E.π = ρ0 ≫ (identityComponentι Z ≫ i) := by
      rw [Category.assoc, ← hρ, ← Category.assoc, ← hρ0, Category.assoc]
    calc xT ≫ E.π.hom.hom = q ≫ (x ≫ E.π.hom.hom) := Category.assoc _ _ _
      _ = q ≫ (z0 ≫ (identityComponentι Z ≫ i).hom.hom) := by rw [h1]
      _ = (q ≫ z0) ≫ (identityComponentι Z ≫ i).hom.hom := (Category.assoc _ _ _).symm
      _ = (w ≫ ρ0.hom.hom) ≫ (identityComponentι Z ≫ i).hom.hom := by rw [hw]
      _ = w ≫ (ρ0 ≫ (identityComponentι Z ≫ i)).hom.hom := by
          rw [Category.assoc, Grp.comp_hom_hom ρ0]
      _ = w ≫ ((identityComponentι ZJ ≫ iJ) ≫ E.π).hom.hom := by rw [key]
      _ = w' ≫ E.π.hom.hom := by
          rw [Grp.comp_hom_hom (identityComponentι ZJ ≫ iJ), ← Category.assoc]
  obtain ⟨c, hc⟩ := SubgroupFunctor.mem_range.mp
    ((E.quotient.fibers_iff ⟨inferInstance, rfl⟩ T xT w').mp hfib)
  have hw' : w' = xT * (c ≫ E.i.hom.hom) := by
    rw [hc, mul_inv_cancel_left]
  have hσw : w' ≫ (adjointAt φ P).hom.hom.hom = w' := by
    change (w ≫ (identityComponentι ZJ).hom.hom ≫ iJ.hom.hom) ≫ _ = _
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, hfixJ]
    rfl
  have hσc : (c ≫ E.i.hom.hom) ≫ (adjointAt φ P).hom.hom.hom = c ≫ E.i.hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom, E.i_comp_adjointAt_hom]
  have hσx : q ≫ (x ≫ (adjointAt φ P).hom.hom.hom) = q ≫ x := by
    have h := hσw
    rw [hw', MonObj.mul_comp, hσc] at h
    rw [← Category.assoc]
    exact mul_right_cancel h
  have hfixx : x ≫ (adjointAt φ P).hom.hom.hom = x := (cancel_epi q).mp hσx
  have hmem : x ∈ (rationalPoints.map iJ).range := by
    change x ∈ (SubgroupFunctor.range iJ).carrier _
    rw [hrepJ.2]
    exact hfixx
  rw [(schemeCentralizer J φ P ZJ iJ hrepJ).1] at hmem
  exact hmem

end Auxiliary

end Langlands.Endoscopy.SimultaneousTransfer
