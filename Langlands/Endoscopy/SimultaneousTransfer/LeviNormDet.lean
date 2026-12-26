import Langlands.Endoscopy.MW.LeviNormProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviAlignment
import Langlands.Endoscopy.SimultaneousTransfer.NormCocharacter
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionFixes
import Langlands.Endoscopy.Weighted.LeviDiscriminantProof
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Absolute.SolvableComplementOfQuotient

/-! # Invariance of the moving torus determinant in Levi norm charts -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison
open scoped PointInstances

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F]

/-- The displacement determinants agree for intertwined actions on two spaces. -/
theorem movingDet_equiv {V W : Type u} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]
    (a : Module.End F V) (b : Module.End F W) (e : V ≃ₗ[F] W)
    (he : ∀ v, e (a v) = b (e v)) : movingDet b = movingDet a := by
  have h : LinearMap.id - b = e.toLinearMap ∘ₗ (LinearMap.id - a) ∘ₗ e.symm.toLinearMap := by
    ext w
    simp [map_sub, he]
  change Weighted.detModuloKernel (LinearMap.id - b) = Weighted.detModuloKernel (LinearMap.id - a)
  rw [h, Weighted.LeviDiscriminant.detModuloKernel_conj]

namespace LeviMatching

private theorem lift_torus [IsAlgClosed F] {S T G : GroupScheme (Spec (CommRingCat.of F))}
    (hS : IsSplitTorus S) (hT : IsSplitTorus T)
    {i : S ⟶ G} {j : T ⟶ G} (hi : Mono i.hom.hom) (hj : IsClosedSubgroup j)
    (s : rationalPoints S ≃* rationalPoints T)
    (hs : ∀ t : rationalPoints S, t ≫ i.hom.hom = s t ≫ j.hom.hom) :
    ∃ e : S ≅ T, e.hom ≫ j = i ∧ ∀ t, rationalPoints.map e.hom t = s t := by
  have : Smooth S.X.hom := hS.smooth
  have : IsReduced S.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ S.X.hom
  have : Mono j.hom.hom := hj.mono_overHom
  obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_algClosed_points (i := i) hj (by
    rintro _ ⟨t, rfl⟩
    exact ⟨s t, (hs t).symm⟩)
  have he (t : rationalPoints S) : rationalPoints.map f t = s t := by
    apply (cancel_mono j.hom.hom).mp
    rw [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, hf, hs]
  have hm : Mono f.hom.hom := by
    have : Mono (f.hom.hom ≫ j.hom.hom) := by
      rw [← Grp.comp_hom_hom, hf]
      exact hi
    exact mono_of_mono (f.hom.hom) j.hom.hom
  have : IsIso f := hS.isIso_of_mono_of_rationalPoints_surjective hT f hm (by
    intro u
    exact ⟨s.symm u, (he _).trans (s.apply_symm_apply u)⟩)
  exact ⟨asIso f, hf, he⟩

variable {G M H K : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {σ : K ≅ K}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- Twisted adjoints commute with the linear inclusion after translating the origin. -/
theorem geometric_adjoint (L : MW.LeviNorm.Inclusion α β)
    (p : rationalPoints (geometricGroup M)) :
    (adjointAt (geometricTwist β) p).hom ≫ (bc).map L.i =
      (bc).map L.i ≫ (adjointAt (geometricTwist α) (L.geometric p)).hom := by
  have h := congrArg (bc).map L.twist
  rw [Functor.map_comp, Functor.map_comp, adjointAt, Iso.trans_hom, Functor.map_comp,
    baseChange_innerIso_hom] at h
  rw [adjointAt, Iso.trans_hom, Category.assoc, innerIso_hom_comp, ← Category.assoc,
    geometricTwist, Functor.mapIso_hom, h, adjointAt, Iso.trans_hom,
    MW.LeviNorm.Inclusion.geometric, innerIso_mul_hom, Category.assoc, Category.assoc]
  rfl

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [IsAffineHom M.X.hom] [IsAffineHom K.X.hom]

section Algebraic
variable {L : MW.LeviNorm.Inclusion α β} {R : MW.LeviNorm.Inclusion θ σ}
  {n : NormChart (geometricTwist β) (geometricTwist σ)}
  {N : NormChart (geometricTwist α) (geometricTwist θ)}

/-- The linear part of the aligned source diagram lifts to an algebraic torus
isomorphism, with the prescribed action on geometric points. -/
private theorem lift_source (hi : IsClosedSubgroup L.i)
    (s : rationalPoints n.P.torus.toGrp ≃* rationalPoints N.P.torus.toGrp)
    (x : rationalPoints (geometricGroup G))
    (hs : ∀ t, L.linear (n.sourceT t) = x⁻¹ * N.sourceT (s t) * x) :
    ∃ e : n.P.torus.toGrp ≅ N.P.torus.toGrp,
      e.hom ≫ N.P.inclusion = n.P.inclusion ≫ (bc).map L.i ≫ ((geometricGroup G).innerIso x).hom ∧
      ∀ t, rationalPoints.map e.hom t = s t := by
  refine lift_torus n.P.isSplitTorus N.P.isSplitTorus ?_ N.P.isMaximalTorus.2.1 s ?_
  · have : Mono n.P.inclusion.hom.hom := n.P.isMaximalTorus.2.1.mono_overHom
    have : Mono ((bc).map L.i).hom.hom := (hi.baseChange (toAlgebraicClosure F)).mono_overHom
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom]
    infer_instance
  · intro t
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
      comp_innerIso_hom, constantPoint_self]
    change x * L.linear (n.sourceT t) * x⁻¹ = N.sourceT (s t)
    rw [hs]
    group

section Lift
variable (hi : IsClosedSubgroup L.i)
  (s : rationalPoints n.P.torus.toGrp ≃* rationalPoints N.P.torus.toGrp)
  (x : rationalPoints (geometricGroup G))
  (hs : ∀ t, L.linear (n.sourceT t) = x⁻¹ * N.sourceT (s t) * x)

/-- The algebraic torus map realizing the specified point equivalence and conjugator. -/
def sourceIso : n.P.torus.toGrp ≅ N.P.torus.toGrp :=
  (lift_source hi s x hs).choose

theorem sourceIso_comp :
    (sourceIso hi s x hs).hom ≫ N.P.inclusion =
      n.P.inclusion ≫ (bc).map L.i ≫ ((geometricGroup G).innerIso x).hom :=
  (lift_source hi s x hs).choose_spec.1

theorem sourceIso_apply (t : rationalPoints n.P.torus.toGrp) :
    rationalPoints.map (sourceIso hi s x hs).hom t = s t :=
  (lift_source hi s x hs).choose_spec.2 t

/-- Translation of the ambient origin by a torus element leaves the pinned
actions intertwined by the same algebraic isomorphism. -/
theorem sourceIso_intertwines (u : rationalPoints N.P.torus.toGrp)
    (hp : L.geometric n.e = (rationalTwist (geometricTwist α)).conj x (N.sourceT u * N.e)) :
    CommGroupScheme.groupHom n.a.torusIso.hom ≫ (sourceIso hi s x hs).hom =
      (sourceIso hi s x hs).hom ≫ CommGroupScheme.groupHom N.a.torusIso.hom := by
  let e := sourceIso hi s x hs
  have he := sourceIso_comp hi s x hs
  have : Mono N.P.inclusion :=
    (Grp.forget _).mono_of_mono_map N.P.isMaximalTorus.2.1.mono_overHom
  apply (cancel_mono N.P.inclusion).mp
  rw [Category.assoc, he, ← Category.assoc, ← n.a.square, n.pinned, Category.assoc,
    ← Category.assoc (adjointAt _ _).hom, geometric_adjoint, hp, Category.assoc,
    adjointAt_conj, Category.assoc e.hom, ← N.torus_square u, ← Category.assoc e.hom, he,
    Category.assoc, Category.assoc]
end Lift

/-- The equality is already true over the geometric field. -/
theorem twistDet_of_aligned (hi : IsClosedSubgroup L.i)
    (align : MW.LeviNorm.Aligned L R n N) : N.twistDet = n.twistDet := by
  obtain ⟨s, -, x, -, u, -, hs, -, hp, -⟩ := align
  have he := sourceIso_intertwines hi s x hs u hp
  apply movingDet_equiv _ _ (Lie.targetEquiv (sourceIso hi s x hs) (AlgebraicClosure F))
  intro v
  rw [Lie.targetEquiv_apply, Lie.targetEquiv_apply, ← targetMapLinear_comp_apply, he,
    targetMapLinear_comp_apply]
end Algebraic

variable [TopologicalSpace F] [IsAffine G.X.left] [IsAffine M.X.left]
  [IsAffine H.X.left] [IsAffine K.X.left] {L : LeviCoordinates α β} {U : LeviCoordinates θ σ}
  {N : NormData α θ} {n : NormData β σ}

/-- Alignment alone identifies the source normalization determinants over the base field. -/
theorem det_of_aligned (align : MW.LeviNorm.Aligned L.normInclusion U.normInclusion n.chart N.chart) :
    N.det = n.det := by
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [N.descends, n.descends]
  exact twistDet_of_aligned (L.rational.isClosedSubgroup.comp L.parabolic.isClosedSubgroup) align

variable {J V : GroupScheme (Spec (CommRingCat.of F))} {φ : J ≅ J} {ψ : V ≅ V}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ}
  [IsAffine J.X.left] [IsAffine V.X.left] {W : AuxiliaryLevi E B}
  [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
  {D : Source α} {R : Source β} {S : Stable E} {T : Stable B}
  {A : Factors N D S} {a : Factors n R T}

/-- Deduce the geometric and determinant parts of Levi compatibility from
alignment and descent, retaining the factor conditions on common strong pairs. -/
theorem compatible_of_aligned
    (align : MW.LeviNorm.Aligned L.normInclusion W.down.normInclusion n.chart N.chart)
    (desc : MW.LeviNorm.Descends n.chart) (compare : Bifactor.LeviBifactorStatement.{u,u,u})
    (roots : ∀ p q, ExtendsPair L W (n := n) (N := N) p q →
      Bifactor.RootRestriction (a.relative.roots p) (A.relative.roots q))
    (cycles : ∀ p q, ExtendsPair L W (n := n) (N := N) p q →
      ∀ r s, ExtendsPair L W (n := n) (N := N) r s →
        Bifactor.PairingRestriction (a.relative.cycles p r) (A.relative.cycles q s))
    (anchor : (∃ p q, ExtendsPair L W (n := n) (N := N) p q) →
      ∃ p q, ExtendsPair L W (n := n) (N := N) p q ∧ a.Δ p = A.Δ q) :
    Compatible L W A a := by
  obtain ⟨h, stable⟩ := forward_of_aligned MW.leviNorm align desc
  exact h.compatible stable (det_of_aligned align) compare roots cycles anchor

end LeviMatching
end Langlands.Endoscopy.SimultaneousTransfer
