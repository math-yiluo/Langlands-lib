import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.AbelianScheme.Tate.PrimeMonodromy
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.IsSepClosed

/-! # Inertia invariants of the rational Tate module over a strictly Henselian trait -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme

/-- The fixed part of the rational `ℓ`-adic Tate module under inertia. Let `W` be a strictly
Henselian discrete valuation ring with fraction field `L`, let `A` be an abelian variety over
`L` with Néron model `N` over `W`, and let `ℓ` be a prime invertible in `W`. At every geometric
point of `Spec L`, the subspace of the rational `ℓ`-adic Tate module of `A` fixed by the whole
finite étale fundamental group of `Spec L` is linearly isomorphic to the rational `ℓ`-adic
Tate module, at the base point, of the identity component of the geometric special fibre
of `N`. -/
def StrictHenselianInertiaInvariantTateStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))) (N : NeronModel W L A) (ℓ : ℕ) [Fact ℓ.Prime],
    IsUnit (ℓ : W) →
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
      (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)))
      (J : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W)))))
      (i : J ⟶ N.geometricSpecialFibre),
      GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
          (CommGroupScheme.groupHom i) →
      Nonempty
        ((⨅ g : FundamentalGroup s (geometricFiberFinite s),
            LinearMap.ker ((Tate.PrimeAdic.rationalMonodromyRepresentation s
              (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1) :
            Submodule ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ)) ≃ₗ[ℚ_[ℓ]]
          GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ)

end Langlands.AbelianScheme
