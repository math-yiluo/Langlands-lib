import Langlands.GroupScheme.IntegralModel.AffineComparison
import Langlands.GroupScheme.IntegralModel.FiniteTypeNeron
import Langlands.GroupScheme.FixedWeil.CoverMap
import Langlands.CommutativeAlgebra.NormalizedCover
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Integral model via the normalized cover -/

noncomputable section
universe u v
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.CommutativeAlgebra.NormalizedCover

variable {R F C : Type u} [CommRing R] [Field F] [Algebra R F] [CommRing C] [Algebra R C]
  (hg : Function.Bijective (generic R F C))

include hg in
theorem etale_normalization [Algebra.Etale F (F ⊗[R] C)] :
    Algebra.Etale F (F ⊗[R] algebra R F C) :=
  Algebra.Etale.of_equiv (AlgEquiv.ofBijective _ hg).symm

include hg in
theorem integralClosure_tensor :
    IsIntegralClosure (algebra R F C) R (algebra R F C ⊗[R] F) := by
  let e := (Algebra.TensorProduct.comm R (algebra R F C) F).trans
    ((AlgEquiv.ofBijective _ hg).restrictScalars R)
  apply IsIntegralClosure.of_algEquiv (algebra R F C) e.symm
  intro x
  apply e.injective
  rw [e.apply_symm_apply]
  change generic R F C (1 ⊗ₜ[R] x) = (x : F ⊗[R] C)
  simp [generic, ← Algebra.TensorProduct.one_def]

include hg in
theorem bijective_lTensor_pullback [Module.Finite R C] :
    Function.Bijective (Algebra.TensorProduct.lTensor (S := F) F (pullback R F C)) := by
  have hinv : Function.LeftInverse (generic R F C)
      (Algebra.TensorProduct.lTensor (S := F) F (pullback R F C)) :=
    fun x => DFunLike.congr_fun (generic_pullback R F C) x
  exact ⟨hinv.injective, fun y => ⟨generic R F C y, hg.1 (hinv _)⟩⟩

end Langlands.CommutativeAlgebra.NormalizedCover

namespace Langlands.GroupScheme.IntegralModel

open CommutativeAlgebra.NormalizedCover

variable {R : Type u} [CommRing R] (F : Type u) [Field F] [Algebra R F]
  {C X : Type u} [CommRing C] [Algebra R C] [Module.Finite R C] [AddCommGroup X]
  {W : Type v} [Group W] (ρ : W →* (C →ₐ[R] C)) (τ : W →* (X ≃ₗ[ℤ] X))
  {G H : GroupScheme (Spec (CommRingCat.of R))}
  (j : G.affinePointFunctor ⟶ FixedWeil.pointFunctor ρ τ)
  (d : H.affinePointFunctor ≅ FixedWeil.pointFunctor (action F ρ) τ)

/-- Compare with the normalized fixed Weil group by pulling each character value
of the original comparison back along normalization. -/
def normalizedComparison : G.affinePointFunctor ⟶ H.affinePointFunctor :=
  j ≫ FixedWeil.coverMap ρ (action F ρ) τ (pullback R F C) (action_pullback F ρ) ≫ d.inv

theorem isIso_normalizedComparison (hg : Function.Bijective (generic R F C))
    (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars R F) j)) :
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars R F) (normalizedComparison F ρ τ j d)) := by
  unfold normalizedComparison
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp,
    ← FixedWeil.coverIso_hom ρ (action F ρ) τ (pullback R F C) (action_pullback F ρ)
      F (bijective_lTensor_pullback hg)]
  infer_instance

variable [IsDomain R] [IsFractionRing R F] [IsAffine G.X.left] [IsAffine H.X.left] [Smooth H.X.hom]

/-- The normalized model of the given generic group, with the generic
identification induced by the comparison and the normalization map. -/
def normalizedModel (hg : Function.Bijective (generic R F C))
    (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars R F) j)) :
    IntegralModel R F ((baseChange (Spec.algebraMap R F)).obj G) :=
  ofAffineComparison F (normalizedComparison F ρ τ j d)
    (isIso_normalizedComparison F ρ τ j d hg hj)

theorem normalizedModel_compatible (hg : Function.Bijective (generic R F C))
    (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars R F) j)) :
    (baseChange (Spec.algebraMap R F)).map
      (AffinePointComparison.map (normalizedComparison F ρ τ j d)) ≫
      (normalizedModel F ρ τ j d hg hj).genericIso.hom = 𝟙 _ :=
  ofAffineComparison_compatible F _ _

end Langlands.GroupScheme.IntegralModel

namespace Langlands.GroupScheme.IntegralModel

open CommutativeAlgebra.NormalizedCover

/-- Existence of the normalized fixed Weil model over the geometric disc.
The comparison from the original group on the original cover need only be
invertible on the generic fibre. -/
def NormalizedNeronStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (C : Type u) [CommRing C] [Algebra (PowerSeries k) C]
    [Module.Finite (PowerSeries k) C] [Module.Free (PowerSeries k) C]
    [Algebra.Etale (LaurentSeries k) (LaurentSeries k ⊗[PowerSeries k] C)]
    (X : Type u) [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X]
    (W : Type v) [Group W] [Finite W], IsUnit (Nat.card W : k) →
    ∀ (ρ : W →* (C →ₐ[PowerSeries k] C)) (τ : W →* (X ≃ₗ[ℤ] X))
      (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries k)))) [IsAffine G.toGrp.X.left]
      (j : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor ρ τ)
      (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries k)
        (LaurentSeries k)) j)),
      let T := (baseChange (Spec.algebraMap (PowerSeries k) (LaurentSeries k))).obj G.toGrp
      haveI : IsAffine T.X.left := by
        change IsAffine (Limits.pullback G.toGrp.X.hom
          (Spec.algebraMap (PowerSeries k) (LaurentSeries k)))
        infer_instance
      ∃ (hg : Function.Bijective (generic (PowerSeries k) (LaurentSeries k) C))
        (H : CommGroupScheme (Spec (CommRingCat.of (PowerSeries k))))
        (_ : IsAffine H.toGrp.X.left) (_ : Smooth H.toGrp.X.hom)
        (d : affinePointFunctor H.toGrp ≅ FixedWeil.pointFunctor (action (LaurentSeries k) ρ) τ),
        let M := normalizedModel (LaurentSeries k) ρ τ j d hg hj
        M.IsFiniteTypeNeron ∧ M.HasGreatestBoundedPoints ∧ Function.Injective M.integralPointMap ∧
        ∃ (n : ℕ) (v : rationalPoints T →* (Fin n → Multiplicative ℤ)),
          Function.Surjective v ∧ v.ker = M.integralPoints

end Langlands.GroupScheme.IntegralModel
