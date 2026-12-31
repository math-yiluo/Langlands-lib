import Langlands.Endoscopy.GeometricTransfer.ArchMatching
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryTorus
import Langlands.Endoscopy.TwistedTransferFactor.DiscriminantProof

/-! # Moving determinants under auxiliary central projection -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer

universe u
variable {F : Type u} [Field F]

section Quotient
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (a : Module.End F V) (b : Module.End F W) (π : V →ₗ[F] W)
    (hs : Function.Surjective π) (he : ∀ v, π (a v) = b (π v))
    (hk : ∀ v, π v = 0 → (LinearMap.id - a : Module.End F V) v = 0)
    (hd : ∀ v, (LinearMap.id - a : Module.End F V) ((LinearMap.id - a : Module.End F V) v) = 0 →
      (LinearMap.id - a : Module.End F V) v = 0)

/-- The isomorphism induced by projection on quotients by the fixed spaces. -/
def movingQuotientEquiv :
    (V ⧸ LinearMap.ker (LinearMap.id - a)) ≃ₗ[F] (W ⧸ LinearMap.ker (LinearMap.id - b)) := by
  let f := LinearMap.id - a
  let g := LinearMap.id - b
  let P := LinearMap.ker f
  let Q := LinearMap.ker g
  have h (v : V) : π (f v) = g (π v) := by
    change π (v - a v) = π v - b (π v)
    rw [map_sub, he]
  have hm : P ≤ Q.comap π := by
    intro v hv
    change g (π v) = 0
    rw [← h, LinearMap.mem_ker.mp hv, map_zero]
  let e := P.mapQ Q π hm
  have hi : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).mpr
    intro x hx
    obtain ⟨v, rfl⟩ := P.mkQ_surjective x
    change Q.mkQ (π v) = 0 at hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply hd
    apply hk
    rw [h]
    exact (Submodule.Quotient.mk_eq_zero _).mp hx
  have ho : Function.Surjective e := by
    intro y
    obtain ⟨w, rfl⟩ := Q.mkQ_surjective y
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨P.mkQ v, rfl⟩
  exact LinearEquiv.ofBijective e ⟨hi, ho⟩

theorem movingQuotientEquiv_apply (v : V) :
    movingQuotientEquiv a b π hs he hk hd (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (π v) := rfl

include hs he hk hd in
/-- An equivariant surjection with fixed kernel preserves the moving determinant
when the displacement upstairs has the same kernel as its square. -/
theorem movingDet_surjective [FiniteDimensional F V] [FiniteDimensional F W] :
    movingDet a = movingDet b := by
  let f := LinearMap.id - a
  let g := LinearMap.id - b
  let P := LinearMap.ker f
  let Q := LinearMap.ker g
  let E := movingQuotientEquiv a b π hs he hk hd
  unfold movingDet
  dsimp only
  rw [← LinearMap.det_conj _ E]
  congr 1
  apply LinearMap.ext
  intro w
  obtain ⟨y, rfl⟩ := E.surjective w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  obtain ⟨v, rfl⟩ := P.mkQ_surjective y
  have hv : π (f v) = g (π v) := by
    change π (v - a v) = π v - b (π v)
    rw [map_sub, he]
  exact congrArg Q.mkQ hv

end Quotient

variable {H J : GroupScheme (Spec (CommRingCat.of F))} {θ : H ≅ H} {φ : J ≅ J}
  [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]

/-- Projection through an auxiliary extension preserves the moving determinant at
any twisted semisimple point. -/
theorem movingDet_project (E : Auxiliary θ φ) (p : rationalPoints J) (hp : TwistedSemisimple φ p) :
    movingDet (adjointDifferential φ p) = movingDet (adjointDifferential θ (E.project p)) := by
  have : IsClosedImmersion E.i.hom.hom.left := E.closed
  have : Mono E.i.hom.hom := Over.mono_of_mono_left _
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have hπ : Smooth E.π.hom.hom.left :=
    E.quotient.smooth_of_smooth_kernel ⟨inferInstance, rfl⟩ E.induced.isTorus.smooth
  refine movingDet_surjective _ _ (Lie.targetMapLinear E.π F)
    (Lie.targetMapLinear_surjective_of_smooth E.π F hπ) ?_ ?_
    (sub_adjointDifferential_of_twistedSemisimple E.upstairs.isConnectedReductive E.innerUp hp)
  · intro v
    rw [adjointDifferential, adjointDifferential, ← targetMapLinear_comp_apply,
      E.adjointAt_hom_comp_π, targetMapLinear_comp_apply]
  · intro v hv
    have h : v ∈ LinearMap.ker (Lie.targetMapLinear E.π F) := hv
    rw [← lie_range_kernelι_eq_ker_targetMapLinear, E.quotient.2.2.2,
      SubgroupFunctor.lie_eq_range _ _ E.i ⟨inferInstance, rfl⟩] at h
    obtain ⟨c, rfl⟩ := h
    rw [LinearMap.sub_apply, LinearMap.id_apply, adjointDifferential,
      ← targetMapLinear_comp_apply, E.i_comp_adjointAt_hom, sub_self]

/-- Representative-wise comparison on the full stable class upstairs. -/
theorem movingDet_project_rep (E : Auxiliary θ φ) (p : Regular φ)
    (R : StableRepresentatives φ p) (q : Regular φ) (hq : q ∈ R.reps) :
    movingDet (adjointDifferential θ (E.project q.val)) = movingDet (adjointDifferential φ p.val) := by
  rw [← movingDet_project E q.val q.property.some.semisimple]
  exact (TwistedTransferFactor.movingDet_geometric φ _ _ (R.stable q hq)).symm

end Langlands.Endoscopy.GeometricTransfer

namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}

theorem projected_root (E : Auxiliary θ φ) (p : Regular φ)
    (R : StableRepresentatives φ p) (q : Regular φ) (hq : q ∈ R.reps) :
    Real.sqrt (absF (movingDet (adjointDifferential θ (E.project q.val)))) = targetRoot p := by
  rw [movingDet_project_rep E p R q hq, targetRoot]

theorem sameRoots [IsAffineHom G.X.hom] (E : Auxiliary θ φ) (N : NormData α θ)
    (R : ∀ p : Regular φ, StableRepresentatives φ p) : SameRoots (E := E) N R :=
  fun δ => projected_root E δ.val (R δ.val)

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
