import Langlands.AbelianScheme.Tate.PrimeMonodromy
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # An invariant nondegenerate pairing on the rational Tate module -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme.Tate.PrimeAdic

/-- Let `L` be a field containing a primitive `ℓ ^ m`-th root of unity for every `m`, for a
prime `ℓ`, and let `A` be an abelian variety over `L`. At every geometric point of `Spec L`,
the rational `ℓ`-adic Tate module of `A` carries a nondegenerate bilinear form invariant under
the monodromy action of the finite étale fundamental group of `Spec L`. The Weil pairing along
a polarization is such a form: its values lie in the rational Tate module of the roots of
unity, on which the fundamental group acts trivially under the hypothesis on `L`. -/
def InvariantRationalPairingStatement : Prop :=
  ∀ (L : Type u) [Field L] (A : AbelianScheme (Spec (.of L))) (ℓ : ℕ) [Fact ℓ.Prime],
    (∀ m : ℕ, ∃ ζ : L, IsPrimitiveRoot ζ (ℓ ^ m)) →
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
      (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤))),
      ∃ β : LinearMap.BilinForm ℚ_[ℓ] (Rational A (Over.mk s) ℓ),
        β.Nondegenerate ∧
          ∀ (g : FundamentalGroup s (geometricFiberFinite s))
            (x y : Rational A (Over.mk s) ℓ),
            β (rationalMonodromyRepresentation s (geometricFiberFinite s) torsionFiniteEtale
                A ℓ hu g x)
              (rationalMonodromyRepresentation s (geometricFiberFinite s) torsionFiniteEtale
                A ℓ hu g y) = β x y

end Langlands.AbelianScheme.Tate.PrimeAdic
