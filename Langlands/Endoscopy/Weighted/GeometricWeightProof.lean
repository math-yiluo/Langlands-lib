import Langlands.Endoscopy.Weighted.GeometricWeight
import Langlands.Endoscopy.StableOrbit.ParametrizationProof

/-! # Separation of rational classes by torus cohomology and their weights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open RationalLie StableOrbit LocalDuality
open scoped CategoryTheory.MonObj

universe u

/-- The inverse of an equivariant isomorphism is equivariant. -/
private theorem symm_smul {Γ G H : Type*} [Group Γ] [Group G] [Group H]
    [MulDistribMulAction Γ G] [MulDistribMulAction Γ H] (e : G ≃* H)
    (he : ∀ (σ : Γ) g, e (σ • g) = σ • e g) (σ : Γ) (t : H) :
    e.symm (σ • t) = σ • e.symm t := by
  apply e.injective
  rw [he, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- Changing coefficients along an equivariant isomorphism and then along its
inverse is the identity on locally constant classes. -/
private theorem mapContinuousH1_symm {Γ G H : Type*} [Group Γ] [TopologicalSpace Γ]
    [Group G] [Group H] [MulDistribMulAction Γ G] [MulDistribMulAction Γ H] (e : G ≃* H)
    (he : ∀ (σ : Γ) g, e (σ • g) = σ • e g)
    (c : LocallyConstantH1 Γ G) :
    mapContinuousH1 e.symm.toMonoidHom (symm_smul e he)
      (mapContinuousH1 e.toMonoidHom he c) = c := by
  obtain ⟨c, hc⟩ := c
  apply Subtype.ext
  change mapH1 e.symm.toMonoidHom (symm_smul e he) (mapH1 e.toMonoidHom he c) = c
  clear hc
  induction c using Quotient.inductionOn with
  | _ z =>
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => e.symm_apply_apply (z.val σ)))

/-- Equal cohomology classes of transported transporter cocycles are exactly
equal rational classes, for any two choices of transporters; with local duality
for the centralizer the classes are finite in number, and the positive weights
are the values of the evaluation cup. -/
theorem weight {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (x : Space M) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (j : T.toGrp ⟶ M) (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j) :
    WeightStatement (K := K) M x T j hj := by
  have h := GaloisPoint.conjugate_isLocallyConstant F K M
  obtain ⟨p, hp⟩ := StableOrbit.parametrization (K ≃ₐ[F] K) (Points K M)
    (Additive (lieKernel M K)) (extend K M x) h
  -- Transporters have equal invariants exactly when their rational classes agree.
  have hinv (g g' : Transporter (Points K M) (extend K M x)) :
      invariant _ _ h g = invariant _ _ h g' ↔ rationalClass _ _ g = rationalClass _ _ g' := by
    constructor
    · intro hgg
      apply p.injective
      apply Subtype.ext
      apply Subtype.ext
      exact (hp g).trans ((congrArg Subtype.val hgg).trans (hp g').symm)
    · intro hc
      apply Subtype.ext
      exact (hp g).symm.trans ((congrArg (fun c => (p c).val.val) hc).trans (hp g'))
  -- Mapping back along the inverse of the centralizer isomorphism recovers the invariant.
  have hback (C : LieClassPoints (Points K M) (extend K M x))
      (c : RationalClasses (Points K M) (extend K M x)) :
      mapContinuousH1 (centralizerEquiv K M x j hj).symm.toMonoidHom
          (symm_smul _ (centralizerEquiv_smul K M x j hj))
          (classInvariant K M x j hj C c) = invariant _ _ h (C.repr c) :=
    mapContinuousH1_symm _ _ _
  have hclass (A B : LieClassPoints (Points K M) (extend K M x))
      (c c' : RationalClasses (Points K M) (extend K M x)) :
      classInvariant K M x j hj A c = classInvariant K M x j hj B c' ↔ c = c' := by
    constructor
    · intro hAB
      have hm := congrArg (mapContinuousH1 (centralizerEquiv K M x j hj).symm.toMonoidHom
        (symm_smul _ (centralizerEquiv_smul K M x j hj))) hAB
      rw [hback, hback] at hm
      rw [← A.class_repr c, ← B.class_repr c']
      exact (hinv _ _).mp hm
    · rintro rfl
      exact congrArg (mapContinuousH1 (centralizerEquiv K M x j hj).toMonoidHom
        (centralizerEquiv_smul K M x j hj))
        ((hinv _ _).mpr ((A.class_repr c).trans (B.class_repr c).symm))
  refine ⟨hclass, fun hT => ?_⟩
  obtain ⟨hfin, -, ⟨d, hd, -⟩, -⟩ := hT
  refine ⟨Finite.of_injective (classInvariant K M x j hj (representatives K M x))
    (fun c c' hcc => (hclass _ _ c c').mp hcc), d, hd, ?_⟩
  intro A B κ c v
  rw [classWeight_eq, (hclass A B c c).mpr rfl, ← hd κ _ v]
  exact Units.val_inj

end Langlands.Endoscopy.Weighted.GeometricLie
