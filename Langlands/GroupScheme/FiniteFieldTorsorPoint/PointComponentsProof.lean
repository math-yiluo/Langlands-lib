import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponents
import Langlands.GroupScheme.QuasiCompactComponentPowers

/-! # The geometric component quotient and coefficient conjugation -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GaloisPoint

open GaloisPointComparison IdentityComponent

universe u

variable (k : Type u) [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))

/-- After passing to sections of the base change, the image of the neutral points
is the kernel defined by the connected component of the identity. -/
theorem map_neutralInclusion_range [LocallyOfFiniteType G.X.hom] :
    (neutralInclusion k G).range.map
        (baseChangeCoeffEquiv k (AlgebraicClosure k) G.toGrp).symm.toMonoidHom =
      rationalIdentityKernel (baseChanged k (AlgebraicClosure k) G.toGrp) := by
  let i := (GroupScheme.baseChange (IdentityComponent.FiniteType.specMap
    (algebraMap k (AlgebraicClosure k)))).map (finiteTypeIdentityComponentι G.toGrp)
  have hi := IdentityComponent.FiniteType.range_eq_identitySet _ i
  rw [Subgroup.map_equiv_eq_comap_symm']
  apply Subgroup.ext
  intro x
  change baseChangeCoeffEquiv k (AlgebraicClosure k) G.toGrp x ∈ (neutralInclusion k G).range ↔
    x ∈ rationalIdentityKernel _
  rw [mem_rationalIdentityKernel_iff_lift _ i hi]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (baseChangeCoeffEquiv k (AlgebraicClosure k)
      (finiteTypeIdentityComponent G.toGrp)).surjective y
    refine ⟨z, ?_⟩
    apply (baseChangeCoeffEquiv k (AlgebraicClosure k) G.toGrp).injective
    exact (baseChangeCoeffEquiv_map k (AlgebraicClosure k)
      (finiteTypeIdentityComponentι G.toGrp) z).trans hy
  · rintro ⟨z, rfl⟩
    exact ⟨_, (baseChangeCoeffEquiv_map k (AlgebraicClosure k)
      (finiteTypeIdentityComponentι G.toGrp) z).symm⟩

/-- The actual scheme component of a geometric point respects coefficient conjugation. -/
theorem geometricPointComponent_smul (g : Gal(AlgebraicClosure k/k)) (x : geometricPoints k G) :
    geometricPointComponent k G (g • x) =
      coefficientComponents k (AlgebraicClosure k) G.toGrp g (geometricPointComponent k G x) := by
  unfold geometricPointComponent
  rw [coefficientComponents_pointComponent]
  apply congrArg (pointComponent _)
  apply (baseChangeCoeffEquiv k (AlgebraicClosure k) G.toGrp).injective
  rw [baseChangeCoeffEquiv_rationalConjugate, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rfl

/-- The quotient by neutral geometric points parametrizes all geometric components
and carries the coefficient action by group automorphisms. -/
theorem pointComponents : PointComponentsStatement := by
  intro k _ G _
  let H := baseChanged k (AlgebraicClosure k) G.toGrp
  let : LocallyOfFiniteType H.X.hom := inferInstanceAs
    (LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap k (AlgebraicClosure k))))
  let q : componentGroup k G ≃* ComponentPointQuotient H :=
    QuotientGroup.congr _ _ (baseChangeCoeffEquiv k (AlgebraicClosure k) G.toGrp).symm
      (map_neutralInclusion_range k G)
  let e : componentGroup k G ≃ GeometricComponents k G.toGrp :=
    q.toEquiv.trans (componentPointQuotientEquiv H)
  have he : ∀ x, e (componentProjection k G x) = geometricPointComponent k G x := fun _ => rfl
  have hc : Function.Surjective (componentProjection k G) := QuotientGroup.mk'_surjective _
  refine ⟨hc, ?_, e, ?_⟩
  · intro hqc
    let : QuasiCompact H.X.hom := inferInstanceAs
      (QuasiCompact (Limits.pullback.snd G.X.hom (baseMap k (AlgebraicClosure k))))
    have := finite_componentPointQuotient_of_quasiCompact H
    exact Finite.of_injective q q.injective
  · -- Transport the permutations first, then use surjectivity to prove the action laws.
    let : SMul Gal(AlgebraicClosure k/k) (componentGroup k G) :=
      ⟨fun g a => e.symm (coefficientComponents k (AlgebraicClosure k) G.toGrp g (e a))⟩
    have hsmul : ∀ (g : Gal(AlgebraicClosure k/k)) x,
        componentProjection k G (g • x) = g • componentProjection k G x := by
      intro g x
      apply e.injective
      rw [he, geometricPointComponent_smul, ← he]
      exact (e.apply_symm_apply _).symm
    let := hc.mulDistribMulAction (componentProjection k G) hsmul
    exact ⟨MulDistribMulAction.toMulAut _ _, he, hsmul, fun _ _ => e.apply_symm_apply _⟩

end Langlands.GroupScheme.GaloisPoint
