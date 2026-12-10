import Langlands.Global.SimilitudeRationalNormMultiplier

/-! # Naturality of the norm and multiplier -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.CentralSimple.UnitaryPoints

open Langlands.GroupScheme.SU3Root Langlands.ReducedNorm Langlands.Shimura

universe u

section Coefficients

variable {F L R T : Type u} [Field F] [Field L] [Algebra F L]
  [CommRing R] [CommRing T] [Algebra F R] [Algebra F T]

private abbrev tensorCoefficientMap (f : R →ₐ[F] T) : L ⊗[F] R →ₐ[L] L ⊗[F] T :=
  Algebra.TensorProduct.map (AlgHom.id L L) f

private abbrev tensorCoefficientUnitMap (f : R →ₐ[F] T) : (L ⊗[F] R)ˣ →* (L ⊗[F] T)ˣ :=
  Units.map (tensorCoefficientMap (L := L) f).toMonoidHom

private theorem tensorCoefficientUnitMap_scalar (f : R →ₐ[F] T) (c : Rˣ) :
    tensorCoefficientUnitMap f (scalarCoefficientUnit F L R c) =
      scalarCoefficientUnit F L T (Units.map f.toMonoidHom c) := Units.ext rfl

variable [Algebra.IsQuadraticExtension F L] [Algebra.IsSeparable F L]

private theorem tensorCoefficientUnitMap_conjugate (f : R →ₐ[F] T) (x : (L ⊗[F] R)ˣ) :
    tensorCoefficientUnitMap f (conjugateCoefficientUnit F L R x) =
      conjugateCoefficientUnit F L T (tensorCoefficientUnitMap f x) := by
  apply Units.ext
  change tensorCoefficientMap f
      (Algebra.TensorProduct.map (conjugation F L).toAlgHom (AlgHom.id F R) (x : L ⊗[F] R)) =
    Algebra.TensorProduct.map (conjugation F L).toAlgHom (AlgHom.id F T)
      (tensorCoefficientMap f (x : L ⊗[F] R))
  generalize (x : L ⊗[F] R) = y
  induction y using TensorProduct.inductionOn with
  | tmul l r => rfl
  | add y z hy hz => simp only [map_add, hy, hz]

end Coefficients

section RestrictedTarget

variable {k F E R T : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]

/-- Change coefficients in both coordinates of the restricted norm and multiplier target. -/
def restrictedNormMultiplierTargetMap (f : R →ₐ[k] T) (n : ℕ) :
    restrictedNormMultiplierTarget k F E R n →* restrictedNormMultiplierTarget k F E T n :=
  (((tensorCoefficientUnitMap (L := E) (tensorCoefficientMap (L := F) f)).prodMap
    (Units.map f.toMonoidHom)).comp (restrictedNormMultiplierTarget k F E R n).subtype).codRestrict
    _ (fun x => by
      have hx := (mem_restrictedNormMultiplierTarget k F E R n x.1).mp x.2
      apply (mem_restrictedNormMultiplierTarget k F E T n _).mpr
      change tensorCoefficientUnitMap (tensorCoefficientMap f) x.1.1 *
          conjugateCoefficientUnit F E (F ⊗[k] T)
            (tensorCoefficientUnitMap (tensorCoefficientMap f) x.1.1) =
        scalarCoefficientUnit F E (F ⊗[k] T)
          (scalarCoefficientUnit k F T (Units.map f.toMonoidHom x.1.2)) ^ n
      simpa only [map_mul, map_pow, tensorCoefficientUnitMap_conjugate,
        tensorCoefficientUnitMap_scalar] using
        congrArg (tensorCoefficientUnitMap (L := E) (tensorCoefficientMap (L := F) f)) hx)

@[simp] theorem restrictedNormMultiplierTargetMap_id (n : ℕ) :
    restrictedNormMultiplierTargetMap (F := F) (E := E) (AlgHom.id k R) n = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change tensorCoefficientMap (tensorCoefficientMap (AlgHom.id k R))
      (x.1.1 : E ⊗[F] (F ⊗[k] R)) = _
    simp only [tensorCoefficientMap, Algebra.TensorProduct.map_id, AlgHom.id_apply,
      MonoidHom.id_apply]
  · rfl

theorem restrictedNormMultiplierTargetMap_comp {U : Type u} [CommRing U] [Algebra k U]
    (f : R →ₐ[k] T) (g : T →ₐ[k] U) (n : ℕ) :
    restrictedNormMultiplierTargetMap (F := F) (E := E) (g.comp f) n =
      (restrictedNormMultiplierTargetMap g n).comp (restrictedNormMultiplierTargetMap f n) := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change tensorCoefficientMap (tensorCoefficientMap (g.comp f))
        (x.1.1 : E ⊗[F] (F ⊗[k] R)) =
      tensorCoefficientMap (tensorCoefficientMap g)
        (tensorCoefficientMap (tensorCoefficientMap f) (x.1.1 : E ⊗[F] (F ⊗[k] R)))
    simp only [tensorCoefficientMap, Algebra.TensorProduct.map_id_comp, AlgHom.comp_apply]
  · rfl

end RestrictedTarget

section Similitudes

variable {k F E B R T : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra k B] [algebraFB : Algebra F B] [Algebra E B]
  [towerKFB : IsScalarTower k F B] [towerFEB : IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
  [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]
variable (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
  (h : ∀ a : B, σ a = τ a)
  (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))

/-- The restricted norm and multiplier map commutes with change of coefficients. -/
theorem restrictedNormMultiplierMap_naturality (f : R →ₐ[k] T) (g : σ.Points R) :
    restrictedNormMultiplierMap T σ τ h hτ (σ.pointsMap f g) =
      restrictedNormMultiplierTargetMap f (reducedDegree E B)
        (restrictedNormMultiplierMap R σ τ h hτ g) := by
  apply Subtype.ext
  apply Prod.ext
  · let eR := tensorEquiv k F B R
    let eT := tensorEquiv k F B T
    change relativeNorm F E B (F ⊗[k] T)
        (Units.map eT.toMonoidHom (Units.map (Algebra.TensorProduct.map f
          (AlgHom.id k B)).toMonoidHom g.1.1)) =
      tensorCoefficientUnitMap (tensorCoefficientMap f)
        (relativeNorm F E B (F ⊗[k] R) (Units.map eR.toMonoidHom g.1.1))
    rw [← relativeNorm_naturality]
    congr 1
    apply Units.ext
    exact tensorEquiv_naturality k F B f _
  · rfl

end Similitudes

end Langlands.CentralSimple.UnitaryPoints

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple.UnitaryPoints
open scoped Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
variable (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
variable {R T : Type} [CommRing R] [CommRing T] [Algebra ℚ R] [Algebra ℚ T]

/-- The change of coefficients map of the common rational multiplier target. -/
def rationalNormMultiplierTargetMap (f : R →ₐ[ℚ] T) :
    σ.rationalNormMultiplierTarget hσ R →* σ.rationalNormMultiplierTarget hσ T := by
  letI := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierTargetMap (F := σ.rationalFixedCenter) (E := RationalCenter B) f _

/-- The rational norm and multiplier commute with a change of coefficient algebra. -/
theorem rationalNormMultiplierMap_naturality (f : R →ₐ[ℚ] T) (g : σ.Points R) :
    σ.rationalNormMultiplierMap hσ T (σ.pointsMap f g) =
      σ.rationalNormMultiplierTargetMap hσ f (σ.rationalNormMultiplierMap hσ R g) := by
  let _ := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierMap_naturality (F := σ.rationalFixedCenter)
    (E := RationalCenter B) (algebraFB := σ.rationalFixedCenterAlgebra)
    (towerKFB := σ.rationalFixedCenterRatTower) (towerFEB := σ.rationalFixedCenterTower)
    σ σ.overRationalFixedCenter
    (fun _ => rfl) (σ.apply_center_eq_conjugation hσ) f g

/-- After a hermitian twist the same map on the target gives naturality. -/
theorem rationalTwistNormMultiplierMap_naturality (h : Bˣ) (hh : σ (h : B) = h)
    (f : R →ₐ[ℚ] T) (g : (σ.hermitianTwist h hh).Points R) :
    σ.rationalTwistNormMultiplierMap hσ T h hh ((σ.hermitianTwist h hh).pointsMap f g) =
      σ.rationalNormMultiplierTargetMap hσ f (σ.rationalTwistNormMultiplierMap hσ R h hh g) := by
  let _ := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierMap_naturality (F := σ.rationalFixedCenter)
    (E := RationalCenter B) (algebraFB := σ.rationalFixedCenterAlgebra)
    (towerKFB := σ.rationalFixedCenterRatTower) (towerFEB := σ.rationalFixedCenterTower)
    (σ.hermitianTwist h hh)
    (σ.overRationalFixedCenter.adjoint h hh) (fun _ => rfl)
    (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ)) f g

end Langlands.Shimura.AlgebraInvolution
