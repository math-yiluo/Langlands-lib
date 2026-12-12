import Langlands.GroupScheme.FiniteFreeAlgebraUnits
import Langlands.Shimura.Unitary.CentralExchangeSplitting
import Langlands.Shimura.Unitary.RationalGroupScheme
import Mathlib.RingTheory.TensorProduct.Pi

/-! # The similitude scheme of an exchanged pair of algebras -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

open GroupScheme

universe u

variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (σ : AlgebraInvolution R (A × B)) (hσ : σ (1, 0) = (0, 1))

private def exchangeSplitting (S : Type u) [CommRing S] [Algebra R S] :
    CentralExchangeSplitting (σ.baseChange S) (S ⊗[R] A) where
  idempotent := (1 : S) ⊗ₜ[R] ((1 : A), (0 : B))
  idempotent_mul_self := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  idempotent_mul_comm x := by
    apply (Algebra.TensorProduct.prodRight R S S A B).injective
    apply Prod.ext <;> simp [Algebra.TensorProduct.prodRight_tmul, ← Algebra.TensorProduct.one_def]
  involution_idempotent := by
    rw [baseChange_tmul, hσ]
    apply (Algebra.TensorProduct.prodRight R S S A B).injective
    apply Prod.ext <;> simp [Algebra.TensorProduct.prodRight_tmul, ← Algebra.TensorProduct.one_def]
  projection := (RingHom.fst _ _).comp (Algebra.TensorProduct.prodRight R S S A B).toRingHom
  lift x := (Algebra.TensorProduct.prodRight R S S A B).symm (x, 0)
  lift_mul x y := by
    apply (Algebra.TensorProduct.prodRight R S S A B).injective
    simp
  projection_lift x := by simp
  lift_projection x := by
    apply (Algebra.TensorProduct.prodRight R S S A B).injective
    apply Prod.ext <;> simp [Algebra.TensorProduct.prodRight_tmul, ← Algebra.TensorProduct.one_def]

variable {κ : Type u} [Fintype κ] (b : Module.Basis κ R (A × B))
  {m : ℕ} (a : Module.Basis (Fin m) R A)

local notation "R₀" => CommRingCat.of R

private abbrev testSections (T : Over (Spec R₀)) : CommAlgCat R :=
  ((algΓ R₀).obj T).unop

/-- In the exchanged case, a point is determined by its first algebra unit and
its multiplier. -/
def exchangePointsEquiv (T : Over (Spec R₀)) :
    (T ⟶ (groupScheme b σ).X) ≃* (testSections T ⊗[R] A)ˣ × (testSections T)ˣ :=
  (pointsEquiv b σ T).trans (exchangeSplitting σ hσ (testSections T)).similitudesEquiv

/-- The first coordinate is the projection onto the first tensor summand. -/
theorem exchangePointsEquiv_fst_val (T : Over (Spec R₀)) (x : T ⟶ (groupScheme b σ).X) :
    ((exchangePointsEquiv σ hσ b T x).1 : testSections T ⊗[R] A) =
      (Algebra.TensorProduct.prodRight R (testSections T) (testSections T) A B
        ((pointsEquiv b σ T x).val.1 : testSections T ⊗[R] (A × B))).1 := rfl

/-- The second coordinate is the original multiplier. -/
theorem exchangePointsEquiv_snd (T : Over (Spec R₀)) (x : T ⟶ (groupScheme b σ).X) :
    (exchangePointsEquiv σ hσ b T x).2 =
      (σ.baseChange (testSections T)).multiplier (pointsEquiv b σ T x) := rfl

private def exchangePointsRestrict {T T' : Over (Spec R₀)} (f : T' ⟶ T) :
    (testSections T ⊗[R] A)ˣ × (testSections T)ˣ →*
      (testSections T' ⊗[R] A)ˣ × (testSections T')ˣ :=
  (Units.map (changeCoefficients (A := A) ((algΓ R₀).map f).unop.hom).toMonoidHom).prodMap
    (Units.map f.left.appTop.hom.toMonoidHom)

private theorem exchangePointsEquiv_naturality {T T' : Over (Spec R₀)} (f : T' ⟶ T)
    (x : T ⟶ (groupScheme b σ).X) :
    exchangePointsEquiv σ hσ b T' (f ≫ x) =
      exchangePointsRestrict f (exchangePointsEquiv σ hσ b T x) := by
  rw [exchangePointsEquiv, MulEquiv.trans_apply, pointsEquiv_naturality]
  apply Prod.ext
  · apply Units.ext
    let c := ((algΓ R₀).map f).unop.hom
    let y : testSections T ⊗[R] (A × B) :=
      ((pointsEquiv b σ T x).val.1 : testSections T ⊗[R] (A × B))
    change (Algebra.TensorProduct.prodRight R (testSections T') (testSections T') A B
        (changeCoefficients c y)).1 =
      changeCoefficients c (Algebra.TensorProduct.prodRight R (testSections T) (testSections T) A B y).1
    induction y using TensorProduct.inductionOn with
    | tmul s z => rfl
    | add z w hz hw => simp only [map_add, Prod.fst_add, hz, hw]
  · rfl

private def productUnitPointsEquiv (T : Over (Spec R₀)) :
    (T ⟶ (FiniteFreeAlgebraUnits.groupScheme (R := R₀) a ⊗ (Gm (Spec R₀)).toGrp).X) ≃*
      (testSections T ⊗[R] A)ˣ × (testSections T)ˣ := by
  let eA : (T ⟶ (FiniteFreeAlgebraUnits.groupScheme (R := R₀) a).X) ≃*
      (testSections T ⊗[R] A)ˣ := FiniteFreeAlgebraUnits.pointsEquiv (R := R₀) a T
  let eGm : (T ⟶ (Gm (Spec R₀)).toGrp.X) ≃* (testSections T)ˣ :=
    Gm.pointsEquiv (Spec R₀) T
  exact (productPointsEquiv _ _ T).trans (eA.prodCongr eGm)

private theorem productUnitPointsEquiv_naturality {T T' : Over (Spec R₀)} (f : T' ⟶ T)
    (x : T ⟶ (FiniteFreeAlgebraUnits.groupScheme (R := R₀) a ⊗ (Gm (Spec R₀)).toGrp).X) :
    productUnitPointsEquiv a T' (f ≫ x) =
      exchangePointsRestrict f (productUnitPointsEquiv a T x) := by
  rw [productUnitPointsEquiv, MulEquiv.trans_apply, productPointsEquiv_naturality]
  apply Prod.ext
  · exact FiniteFreeAlgebraUnits.pointsEquiv_naturality (R := R₀) a f _
  · exact Gm.pointsEquiv_naturality (Spec R₀) f _

/-- For an exchanged pair, the similitude group scheme is the product of the
unit group of the first factor and the multiplicative group. -/
def exchangeIso :
    groupScheme b σ ≅ FiniteFreeAlgebraUnits.groupScheme (R := R₀) a ⊗ (Gm (Spec R₀)).toGrp :=
  isoOfPointModels (fun T => (testSections T ⊗[R] A)ˣ × (testSections T)ˣ)
    exchangePointsRestrict (exchangePointsEquiv σ hσ b) (productUnitPointsEquiv a)
    (fun f x => exchangePointsEquiv_naturality σ hσ b f x)
    (fun f x => productUnitPointsEquiv_naturality a f x)

/-- On points, the split isomorphism records the first unit coordinate and the multiplier. -/
theorem exchangeIso_hom_points (T : Over (Spec R₀)) (x : T ⟶ (groupScheme b σ).X) :
    let coordinates := productPointsEquiv (FiniteFreeAlgebraUnits.groupScheme (R := R₀) a)
      (Gm (Spec R₀)).toGrp T (x ≫ (exchangeIso σ hσ b a).hom.hom.hom)
    (FiniteFreeAlgebraUnits.pointsEquiv (R := R₀) a T coordinates.1,
      Gm.pointsEquiv (Spec R₀) T coordinates.2) = exchangePointsEquiv σ hσ b T x :=
  isoOfPointModels_hom (fun T => (testSections T ⊗[R] A)ˣ × (testSections T)ˣ)
    exchangePointsRestrict (exchangePointsEquiv σ hσ b) (productUnitPointsEquiv a)
    (fun f y => exchangePointsEquiv_naturality σ hσ b f y)
    (fun f y => productUnitPointsEquiv_naturality a f y) T x

end Langlands.Shimura.AlgebraInvolution.SchemeModel
