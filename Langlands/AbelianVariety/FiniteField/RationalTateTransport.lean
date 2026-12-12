import Langlands.AbelianVariety.FiniteField.RationalTateGeometricPoint
import Langlands.AbelianScheme.Tate.PrimeBaseChange

/-! # Transport of scalar-extended rational Tate maps -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

namespace Langlands.AbelianScheme.Tate.PrimeAdic

variable {S S' : Scheme.{u}} {A B A' B' : AbelianScheme S}
variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Pullback of a scalar-extended rational homomorphism acts through the
canonical base-change identifications of the Tate modules. -/
theorem extendRationalTateHomMapAt_baseChange (b : S' ⟶ S) (T : Over S')
    (z : ℚ_[ℓ] ⊗[ℚ] Hom0 A B) :
    LinearEquiv.arrowCongr (rationalBaseChange b A T ℓ) (rationalBaseChange b B T ℓ)
      (extendRationalTateHomMapAt ((baseChange b).obj A) ((baseChange b).obj B) ℓ T
        ((rationalBaseChangeHom b).baseChange ℚ_[ℓ] z)) =
      extendRationalTateHomMapAt A B ℓ ((Over.map b).obj T) z := by
  induction z using TensorProduct.inductionOn with
  | tmul c f =>
    simp only [LinearMap.baseChange_tmul, extendRationalTateHomMapAt,
      LinearMap.liftBaseChange_tmul, map_smul]
    congr 1
    apply LinearMap.ext
    intro x
    change rationalBaseChange b B T ℓ
        (rationalHomMap T ℓ (rationalBaseChangeHom b f) ((rationalBaseChange b A T ℓ).symm x)) =
      rationalHomMap ((Over.map b).obj T) ℓ f x
    rw [rationalBaseChange_homMap, LinearEquiv.apply_symm_apply]
  | add z w hz hw => simp only [_root_.map_add, hz, hw]

/-- A scheme isomorphism induces a linear equivalence of its rational
prime Tate modules over the given test scheme. -/
def rationalSchemeIso (T : Over S) (i : A ≅ A') :
    Rational A T ℓ ≃ₗ[ℚ_[ℓ]] Rational A' T ℓ :=
  ((rationalFunctor T ℓ).mapIso i).toLinearEquiv

@[simp]
theorem rationalSchemeIso_apply (T : Over S) (i : A ≅ A') (x : Rational A T ℓ) :
    rationalSchemeIso ℓ T i x = rationalMap T ℓ i.hom x := rfl

@[simp]
theorem rationalSchemeIso_symm_apply (T : Over S) (i : A ≅ A') (x : Rational A' T ℓ) :
    (rationalSchemeIso ℓ T i).symm x = rationalMap T ℓ i.inv x := rfl

/-- Conjugating homomorphisms by isomorphisms of abelian schemes transports
their images in the scalar-extended rational Tate comparison. -/
theorem extendRationalTateHomMapAt_congr_scheme (T : Over S)
    (i : A ≅ A') (j : B ≅ B') (z : ℚ_[ℓ] ⊗[ℚ] Hom0 A B) :
    LinearEquiv.arrowCongr (rationalSchemeIso ℓ T i) (rationalSchemeIso ℓ T j)
      (extendRationalTateHomMapAt A B ℓ T z) =
    extendRationalTateHomMapAt A' B' ℓ T
      ((((comp0 A' B B').flip (homToHom0 j.hom)).comp
        (comp0 A' A B (homToHom0 i.inv))).baseChange ℚ_[ℓ] z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c f =>
    simp only [LinearMap.baseChange_tmul, extendRationalTateHomMapAt,
      LinearMap.liftBaseChange_tmul, map_smul]
    congr 1
    apply LinearMap.ext
    intro x
    change rationalSchemeIso ℓ T j (rationalHomMap T ℓ f ((rationalSchemeIso ℓ T i).symm x)) =
      rationalHomMap T ℓ
        (comp0 A' B B' (comp0 A' A B (homToHom0 i.inv) f) (homToHom0 j.hom)) x
    rw [rationalSchemeIso_apply, rationalSchemeIso_symm_apply]
    change _ = rationalHomMap T ℓ
      (Rationalization.comp _ _ _ (Rationalization.comp _ _ _ (Rationalization.ofHom i.inv) f)
        (Rationalization.ofHom j.hom)) x
    rw [rationalHomMap_comp, LinearMap.comp_apply, rationalHomMap_comp, LinearMap.comp_apply,
      rationalHomMap_ofHom, rationalHomMap_ofHom]
  | add z w hz hw => simp only [_root_.map_add, hz, hw]

end Langlands.AbelianScheme.Tate.PrimeAdic
