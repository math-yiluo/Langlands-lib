import Langlands.Endoscopy.Weighted.JacobianTrace
import Langlands.Endoscopy.Weighted.DiagonalSimpleRamification

/-! # Ramification from a free orbit in the normalization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Ngo MvPolynomial RootInduction.DiagonalModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {k A L : Type*} [Field k] [CommRing A] [Field L]
    [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L]
    {n : ℕ} (E : Type*) [Field E] [Algebra E L]

/-- The coordinates in the normalization form a free orbit over the base field,
with polynomial values in the base ring. The equations are tested in the field. -/
structure IntegralPolynomialFibre (f : Fin n → MvPolynomial (Fin n) k)
    (x : Fin n → integralClosure A L) (y : Fin n → A) : Prop where
  free : ∀ g : Gal(L/E), (∀ i, g (x i) = x i) → g = 1
  image : ∀ i, aeval (fun j => (x j : L)) (f i) = algebraMap A L (y i)

variable {E} [Algebra A E] [IsFractionRing A E] [IsScalarTower A E L]
    [IsDedekindDomain A] [FiniteDimensional E L] [IsGalois E L]
    {f : Fin n → MvPolynomial (Fin n) k} {x : Fin n → integralClosure A L} {y : Fin n → A}

/-- A polynomial multiple of the squared Jacobian taking a simple base value
bounds the ramification index by two. -/
theorem IntegralPolynomialFibre.ramification_le_two (h : IntegralPolynomialFibre E f x y)
    (q : @Ideal (integralClosure A L) (inferInstance : CommRing _).toCommSemiring.toSemiring)
    [q.IsMaximal] (a : A) (ha : SimpleZeroAt (chartContraction q) a)
    (D : MvPolynomial (Fin n) k) (hd : polynomialJacobian f ^ 2 ∣ D)
    (hD : aeval (fun j => (x j : L)) D = algebraMap A L a) :
    chartRamificationIdx q ≤ 2 := by
  have : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A E L
  have : Module.Finite A (integralClosure A L) :=
    IsIntegralClosure.finite A E L (integralClosure A L)
  have : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A E L (integralClosure A L)
  have : IsGaloisGroup Gal(L/E) A (integralClosure A L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ E L
  have : Module.IsTorsionFree A L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq A E L]
    exact (algebraMap E L).injective.comp (IsFractionRing.injective A E)
  let := ((algebraMap A (integralClosure A L)).comp (algebraMap k A)).toAlgebra
  let v : integralClosure A L →ₐ[k] L :=
    { (integralClosure A L).val.toRingHom with
      commutes' := fun c => (IsScalarTower.algebraMap_apply k A L c).symm }
  have hv : Function.Injective v := Subtype.val_injective
  have hval (g : Gal(L/E)) (i : Fin n) : aeval (g • x) (f i) =
      algebraMap A (integralClosure A L) (y i) := by
    let u : integralClosure A L →ₐ[k] L :=
      { ((integralClosure A L).val.toRingHom.comp
          (MulSemiringAction.toRingHom Gal(L/E) _ g)) with
        commutes' := fun c => by
          change g (algebraMap A L (algebraMap k A c)) = _
          rw [IsScalarTower.algebraMap_apply A E L, g.commutes,
            ← IsScalarTower.algebraMap_apply A E L, ← IsScalarTower.algebraMap_apply k A L] }
    have hh : aeval x (f i) = algebraMap A (integralClosure A L) (y i) := by
      apply hv
      rw [comp_aeval_apply]
      exact h.image i
    apply hv
    rw [comp_aeval_apply]
    change aeval (fun j => u (x j)) (f i) = algebraMap A L (y i)
    rw [← comp_aeval_apply x u, hh]
    change g (algebraMap A L (y i)) = _
    rw [IsScalarTower.algebraMap_apply A E L, g.commutes]
  apply jacobian_ramification_le_two (G := Gal(L/E)) (f := f) (x := x) q _ _ a ha.1 ha.2
  · have hD' : aeval x D = algebraMap A (integralClosure A L) a := by
      apply hv
      rw [comp_aeval_apply]
      exact hD
    rw [← hD', ← map_pow]
    exact map_dvd (aeval x) hd
  · exact fun g hg => h.free g fun i => congrArg Subtype.val (congrFun hg i)
  · intro g i
    have hi := hval 1 i
    rw [one_smul] at hi
    exact (hval g i).trans hi.symm

end Langlands.Endoscopy.Weighted
