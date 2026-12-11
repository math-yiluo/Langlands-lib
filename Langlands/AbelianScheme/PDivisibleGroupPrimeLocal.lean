import Langlands.AbelianScheme.PDivisibleGroupFunctor
import Langlands.AbelianScheme.Tate.PrimeLocalizedHom

/-! # Prime-local homomorphisms on the abelian p-divisible group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Padic TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.AbelianScheme

variable (R : CommRingCat.{u}) (p : ℕ) [Fact p.Prime]

/-- Homomorphisms with denominators prime to `p` act on the integral kernel tower. -/
def primeLocalPDivisibleGroupFunctor : PrimeToPCategory p (Spec R) ⥤ PDivisibleGroup R p :=
  CoefficientExtension.changeCoefficients (PrimeLocalIntegers.toPadicInt p) ⋙
    CoefficientExtension.lift ℤ_[p] (pDivisibleGroupFunctor R p)

variable {R}

@[simp]
theorem primeLocalPDivisibleGroupFunctor_map_homToHomP {A B : AbelianScheme (Spec R)}
    (f : A ⟶ B) :
    (primeLocalPDivisibleGroupFunctor R p).map (homToHomP p f :
        CoefficientExtension.of A ⟶ CoefficientExtension.of B) =
      (pDivisibleGroupFunctor R p).map f := by
  change CoefficientExtension.liftHom ℤ_[p] (pDivisibleGroupFunctor R p)
    (CoefficientExtension.changeHom (PrimeLocalIntegers.toPadicInt p) A B
      (CoefficientExtension.ofHom (PrimeLocalIntegers p) f)) = _
  rw [CoefficientExtension.changeHom_ofHom, CoefficientExtension.liftHom_ofHom]

/-- The prime-local action, included into the rational tower category, agrees
with the rational action on prime-local homomorphisms. -/
theorem rationalPDivisibleGroupFunctor_map_primeToPRationalization
    {A B : AbelianScheme (Spec R)} (f : HomP p A B) :
    (rationalPDivisibleGroupFunctor R p).map ((primeToPRationalization p (Spec R)).map
        (f : CoefficientExtension.of A ⟶ CoefficientExtension.of B)) =
      PDivisibleGroup.RationalHom.ofHom ((primeLocalPDivisibleGroupFunctor R p).map
        (f : CoefficientExtension.of A ⟶ CoefficientExtension.of B)) := by
  let F := pDivisibleGroupFunctor R p
  change Rationalization.liftHom (F ⋙ PDivisibleGroup.RationalCategory.inclusion)
      (homPToHom0 p A B f) =
    PDivisibleGroup.RationalHom.ofHom (CoefficientExtension.liftHom ℤ_[p] F
      (CoefficientExtension.changeHom (PrimeLocalIntegers.toPadicInt p) A B f))
  induction f using TensorProduct.inductionOn with
  | add f g hf hg => simp only [map_add, hf, hg]
  | tmul a f =>
    simp only [homPToHom0_tmul, Rationalization.liftHom_tmul, CoefficientExtension.changeHom_tmul,
      CoefficientExtension.liftHom_tmul]
    change (PrimeLocalIntegers.toRat p a) • PDivisibleGroup.RationalHom.ofHom (F.map f) =
      PDivisibleGroup.RationalHom.ofHom (PrimeLocalIntegers.toPadicInt p a • F.map f)
    rw [map_smul, ← algebraMap_smul ℚ_[p] (PrimeLocalIntegers.toRat p a),
      ← algebraMap_smul ℚ_[p] (PrimeLocalIntegers.toPadicInt p a),
      PrimeLocalIntegers.algebraMap_toPadicInt]

end Langlands.AbelianScheme
