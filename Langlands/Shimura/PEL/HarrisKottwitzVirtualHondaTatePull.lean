import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCrystal
import Mathlib.Algebra.Algebra.Opposite

/-! # The right action on the rational Dieudonné module -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands Langlands.AbelianScheme MulOpposite
open scoped TensorProduct Padic

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- The p-adic endomorphism algebra acts faithfully on the right, and the
semilinear Frobenius commutes with this action. -/
def VirtualCrystalActionStatement (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [CharP k p] [PerfectRing k p] (D : DieudonneRealization p k)
    (A : AbelianScheme (Spec (CommRingCat.of k))) : Prop :=
  let G := A.pDivisibleGroup p
  let K := FractionRing (WittVector p k)
  letI : Algebra ℚ_[p] K := (DieudonneModule.padicToWittFraction p k).toAlgebra
  letI := Algebra.restrictScalars ℚ_[p] K (Module.End K (D.obj G).RationalSpace)
  ∃ R : (ℚ_[p] ⊗[ℚ] End0 A)ᵐᵒᵖ →ₐ[ℚ_[p]] Module.End K (D.obj G).RationalSpace,
    Function.Injective R ∧
    (∀ f : End0 A, R (op (1 ⊗ₜ[ℚ] f)) = D.rationalMap (G := G) (H := G)
      ((rationalPDivisibleGroupFunctor (CommRingCat.of k) p).map f.asHom)) ∧
    ∀ c x, (D.obj G).rationalFrobenius (R c x) = R c ((D.obj G).rationalFrobenius x)

end Langlands.Shimura.PEL.KottwitzPointCount
