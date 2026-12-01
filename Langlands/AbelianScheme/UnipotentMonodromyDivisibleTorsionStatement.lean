import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.AbelianScheme.Tate.PrimeMonodromy
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Mathlib.FieldTheory.Separable

/-! # Rationality of divisible torsion under unipotent monodromy -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.FiniteEtale
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

/-- Let `A` be an abelian variety over a field `L` and `ℓ` a prime invertible in `L` such that, at
every geometric point of `Spec L`, every element of the finite étale fundamental group of `Spec L`
acts unipotently on the rational `ℓ`-adic Tate module of `A`. Let `L'` be a finite separable
extension of `L`, and let `a 0, a 1, …` be `L'`-valued points of `A` such that `a 0` is killed by a
power of `ℓ` and `a (r + 1) ^ ℓ = a r` (the group law of `A` written multiplicatively) for every
`r`. Then every `a r` is the restriction of an `L`-valued point of `A`. -/
def UnipotentMonodromyDivisibleTorsionStatement : Prop :=
  ∀ (L : Type u) [Field L] (A : AbelianScheme (Spec (.of L))) (ℓ : ℕ) [Fact ℓ.Prime],
    IsUnit (ℓ : L) →
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
        (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)))
        (g : FundamentalGroup s (geometricFiberFinite s)),
        IsNilpotent ((Tate.PrimeAdic.rationalMonodromyRepresentation s
          (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1)) →
    ∀ (L' : Type u) [Field L'] [Algebra L L'] [Module.Finite L L'] [Algebra.IsSeparable L L']
      (a : ℕ → (Over.mk (Spec.algebraMap L L') ⟶ A.toGrp.X)) (ν : ℕ),
      a 0 ^ (ℓ ^ ν) = 1 → (∀ r, a (r + 1) ^ ℓ = a r) →
      ∀ r, ∃ b : Over.mk (𝟙 (Spec (.of L))) ⟶ A.toGrp.X,
        Over.homMk (U := Over.mk (Spec.algebraMap L L')) (V := Over.mk (𝟙 (Spec (.of L))))
          (Spec.algebraMap L L') (Category.comp_id _) ≫ b = a r

end Langlands.AbelianScheme
