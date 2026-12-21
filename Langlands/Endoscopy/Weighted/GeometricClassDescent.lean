import Langlands.Endoscopy.Weighted.TransporterNorm
import Langlands.Endoscopy.Weighted.GeometricWeight
import Langlands.Endoscopy.Weighted.GeometricLieProof

/-! # Rational Lie classes under coprime Galois extensions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction RationalLie StableOrbit
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] (Ω : Type u) [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (x : Space M)
  (A : LieClassPoints (Points Ω M) (extend Ω M x))
  [Finite (RationalClasses (Points Ω M) (extend Ω M x))]

/-- Modulus computed from a choice of geometric transporters over the base field. -/
def classModulus : ℕ := transporterModulus A.repr

omit [IsAffineHom M.X.hom] in
theorem finite_galois_orbit (g : Points Ω M) : (orbit (Ω ≃ₐ[F] Ω) g).Finite :=
  (GaloisPoint.conjugate_isLocallyConstant F Ω M g).range_finite

theorem classModulus_pos : 0 < classModulus Ω M x A :=
  transporterModulus_pos A.repr (finite_galois_orbit Ω M)

variable {E : Type u} [Field E] [Algebra F E]

omit [IsSepClosure F Ω] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] in
/-- Extending a rational Lie element through a coefficient embedding agrees with
direct extension. -/
theorem extend_tower (f : E →ₐ[F] Ω) (y : Space M) :
    lieKernelMapLinear M f (extend E M y).val = (extend Ω M y).val := by
  have he : f.comp (Algebra.ofId F E) = Algebra.ofId F Ω := AlgHom.ext fun a => f.commutes a
  apply Additive.toMul.injective
  change lieKernelMap M f (lieKernelMap M (Algebra.ofId F E) y.toMul) =
    lieKernelMap M (Algebra.ofId F Ω) y.toMul
  rw [← lieKernelMap_comp, he]

/-- For extension degree coprime to the class modulus, conjugacy by any point
of the Levi over the extension suffices for equality of the original classes. -/
theorem class_eq_of_conjugate [FiniteDimensional F E] [IsGalois F E]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (j : T.toGrp ⟶ M)
    (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j)
    (hd : (classModulus Ω M x A).Coprime (Module.finrank F E))
    (c d : RationalClasses (Points Ω M) (extend Ω M x)) (g : Points E M)
    (hg : g • (extend E M (endpoint Ω M x (A.repr d))).val =
      (extend E M (endpoint Ω M x (A.repr c))).val) : c = d := by
  have : IsSepClosed Ω := (inferInstance : IsSepClosure F Ω).sep_closed
  let f : E →ₐ[F] Ω := IsSepClosed.lift
  let : Algebra E Ω := f.toRingHom.toAlgebra
  have : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let r : (Ω ≃ₐ[F] Ω) →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E
  have he : r.ker.index = Module.finrank F E := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (AlgEquiv.restrictNormalHom_surjective Ω),
      Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup (E ≃ₐ[F] E)) ≃* _).toEquiv,
      IsGalois.card_aut_eq_finrank]
  have hc (a b : isotropy (Points Ω M) (extend Ω M x)) : a * b = b * a := by
    apply (centralizerEquiv Ω M x j hj).injective
    rw [map_mul, map_mul, mul_comm]
  rw [← he] at hd
  refine (A.class_repr c).symm.trans ((rationalClass_eq_of_index A.repr hc
    (finite_galois_orbit Ω M) r.ker hd c d (Lie.affineMap M f g) ?_ ?_).trans (A.class_repr d))
  · have h := congrArg (lieKernelMapLinear M f) hg
    change lieKernelMapLinear M f (adjoint M E g _) = _ at h
    rw [adjoint_naturality, extend_tower, extend_tower, extend_endpoint, extend_endpoint] at h
    exact h
  · intro σ hσ
    have hr : σ.restrictNormal E = 1 := hσ
    have hf : σ.toAlgHom.comp f = f := by
      ext a
      change σ (algebraMap E Ω a) = algebraMap E Ω a
      rw [← σ.restrictNormal_commutes, hr, AlgEquiv.one_apply]
    change Lie.affineMap M σ.toAlgHom (Lie.affineMap M f g) = _
    rw [← Lie.affineMap_comp, hf]

end Langlands.Endoscopy.Weighted.GeometricLie
