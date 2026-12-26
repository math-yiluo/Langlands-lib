import Langlands.Endoscopy.Weighted.ShiftedTorusInclusion
import Langlands.Endoscopy.Weighted.GeometricComplexEvaluation
import Langlands.Endoscopy.Weighted.GeometricWeight
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # The square of tori for a shifted Lie centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie StableOrbit GaloisPointComparison
open Principal LeviCoverIndexProof TorusAbelianization
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
  {p : DiagramPinned F K} {X : p.lie} {B : ShiftedClass p X}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : B.n.group ⟶ G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : LieOrbitFactor (Points K p.group) (extend K p.group X) (Points K T.toGrp)}

/-- An algebraic realization of the upper torus coordinates of a Lie orbit. -/
structure UpperTorus (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (d : LieOrbitFactor (Points K p.group) (extend K p.group X) (Points K T.toGrp)) where
  torus : IsTorus T.toGrp
  u : T.toGrp ⟶ p.group
  coord : ∀ x : Points K T.toGrp, x ≫ u.hom.hom = (d.e.symm x).val

namespace TorusPlacement
variable (P : B.TorusPlacement i) (A : UpperTorus T d)

include P in
/-- The covering map sends the upper torus into the lower Lie centralizer. -/
theorem upper_le : SubgroupFunctor.range (A.u ≫ B.D.f) ≤
    Lie.elementCentralizer B.n.group B.basePoint.toMul := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : Smooth T.toGrp.X.hom := A.torus.smooth
  have : IsReduced T.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      F _ T.toGrp.X.hom
  rw [← P.stabilizer.2]
  refine SplitExistence.range_le_of_extPoints K P.lowerMaximal.2.1 fun x => ?_
  change Points K T.toGrp at x
  obtain ⟨v, hv⟩ := (P.mem_lower_iff d _).mp
    ((B.mem_stabilizer_iff _).mpr (d.e.symm x).property)
  refine ⟨v, hv.trans ?_⟩
  change (d.e.symm x).val ≫ B.D.f.hom.hom = x ≫ (A.u ≫ B.D.f).hom.hom
  rw [← A.coord, Category.assoc, Grp.comp_hom_hom]

/-- The differential in the geometric stabilizer complex. -/
def differential : T ⟶ P.S :=
  Additive.ofMul (P.stabilizer.factorHom (A.u ≫ B.D.f) (P.upper_le A))

theorem differential_comp : CommGroupScheme.groupHom (P.differential A) ≫ P.s = A.u ≫ B.D.f :=
  P.stabilizer.factorHom_comp _ _

/-- Replace the subgroup of points in degree one by the points of its representing torus. -/
def coordinates : (B.stabilizerComplex d).Map (GeometricIntegralForms.points K (P.differential A)) where
  f₀ := MonoidHom.id _
  f₁ := (centralizerEquiv K B.n.group B.basePoint P.s P.stabilizer).toMonoidHom
  eq₀ _ _ := rfl
  eq₁ := centralizerEquiv_smul K B.n.group B.basePoint P.s P.stabilizer
  comm x := by
    let e := centralizerEquiv K B.n.group B.basePoint P.s P.stabilizer
    apply e.symm.injective
    change e.symm (e (B.torusMap d x)) = _
    refine (e.symm_apply_apply (B.torusMap d x)).trans ?_
    apply Subtype.ext
    change (d.e.symm x).val ≫ B.D.f.hom.hom =
      (x ≫ (CommGroupScheme.groupHom (P.differential A)).hom.hom) ≫ P.s.hom.hom
    rw [← A.coord, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
      ← P.differential_comp, Grp.comp_hom_hom]
  regular _ hz := hz

variable {C D : GroupScheme (Spec (CommRingCat.of F))} {δ : D ⟶ G} {q : C ⟶ D}
  (h : IsSimplyConnectedDerivedCover δ q) (f : p.group ⟶ C)
  (hsq : f ≫ q ≫ δ = B.D.f ≫ i)

include hsq in
private theorem lift_condition :
    (A.u ≫ f) ≫ q ≫ δ = (CommGroupScheme.groupHom (P.differential A) ≫ P.intoTorus) ≫ P.t := by
  rw [Category.assoc, hsq, Category.assoc, P.intoTorus_comp, ← Category.assoc,
    ← Category.assoc, P.differential_comp]

/-- Lift the upper map to the scheme-theoretic preimage of the ambient torus. -/
def intoPreimage : T ⟶ (P.choice h).scTorus :=
  Additive.ofMul (Limits.pullback.lift (f := q ≫ δ) (g := P.t) (A.u ≫ f)
    (CommGroupScheme.groupHom (P.differential A) ≫ P.intoTorus) (P.lift_condition A f hsq))

theorem square : P.differential A ≫ (Additive.ofMul P.intoTorus : P.S ⟶ P.T) =
    P.intoPreimage A h f hsq ≫ (P.choice h).scToTorus :=
  congrArg Additive.ofMul (Limits.pullback.lift_snd _ _ (P.lift_condition A f hsq)).symm

theorem inclusion_preimage (x : Points K T.toGrp) :
    (P.inclusion d h f hsq).val.p.f₀ x = GeometricIntegralForms.push F K (P.intoPreimage A h f hsq) x := by
  apply (ambient K (P.choice h)).injective
  have e := (P.inclusion d h f hsq).val.stabilizer (d.e.symm x)
  rw [d.e.apply_symm_apply] at e
  refine e.trans ?_
  have hs : CommGroupScheme.groupHom (P.intoPreimage A h f hsq) ≫ (P.choice h).scInclusion =
      A.u ≫ f := Limits.pullback.lift_fst _ _ (P.lift_condition A f hsq)
  change (d.e.symm x).val ≫ f.hom.hom =
    (x ≫ (CommGroupScheme.groupHom (P.intoPreimage A h f hsq)).hom.hom) ≫
      (P.choice h).scInclusion.hom.hom
  rw [← A.coord, Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← hs, Grp.comp_hom_hom]
  rfl

/-- The square computes the inclusion on both components of a representative. -/
theorem inclusion_push (x : ((K ≃ₐ[F] K) → Points K T.toGrp) × B.lower d) :
    (P.inclusion d h f hsq).val.p.push x =
      (GeometricIntegralForms.pointMap K (P.square A h f hsq)).push ((P.coordinates A).push x) := by
  apply Prod.ext
  · funext σ
    exact P.inclusion_preimage A h f hsq (x.1 σ)
  · let e := centralizerEquiv K B.n.group B.basePoint P.s P.stabilizer
    have he : P.element d (e x.2) = x.2 := e.symm_apply_apply x.2
    exact (congrArg (P.inclusion d h f hsq).val.p.f₁ he.symm).trans
      (P.inclusion_torus d h f hsq (e x.2))

end TorusPlacement
end Langlands.Endoscopy.Weighted.ShiftedClass
