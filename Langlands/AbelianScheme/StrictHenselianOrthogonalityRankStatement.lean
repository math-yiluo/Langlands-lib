import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.AbelianScheme.Tate.PrimeMonodromy
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.IsSepClosed

/-! # The rank inequality of Grothendieck's orthogonality theorem over a strictly Henselian trait -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme

/-- The rank inequality of Grothendieck's orthogonality theorem, in a form free of duality.
Let `W` be a strictly Henselian discrete valuation ring with fraction field `L`, let `A` be an
abelian variety over `L` with Néron model `N` over `W`, and let `ℓ` be a prime invertible in
`W`. Let `J` be the identity component of the geometric special fibre of `N`, and let
`q : J → B` be a smooth surjective homomorphism onto an abelian variety of dimension `a` with
smooth, affine and connected kernel. At every geometric point of `Spec L`, write `V` for the
subspace of the rational `ℓ`-adic Tate module of `A` fixed by the finite étale fundamental
group and `I` for the sum of the images of `g - 1` over its elements. Then
`2 a + dim (V ∩ I) ≤ dim V`. -/
def StrictHenselianOrthogonalityRankStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))) (N : NeronModel W L A) (ℓ : ℕ) [Fact ℓ.Prime],
    IsUnit (ℓ : W) →
    ∀ (J : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W)))))
      (i : J ⟶ N.geometricSpecialFibre),
      GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
          (CommGroupScheme.groupHom i) →
    ∀ (B : AbelianScheme (Spec (.of (AlgebraicClosure (ResidueField W))))) (a : ℕ),
      B.HasRelativeDimension a →
    ∀ (q : J ⟶ B.toCommGroupScheme),
      Smooth (CommGroupScheme.hom q) → Surjective (CommGroupScheme.hom q) →
      Smooth (CommGroupScheme.kernel q).X.hom → IsAffineHom (CommGroupScheme.kernel q).X.hom →
      ConnectedSpace (CommGroupScheme.kernel q).X.left →
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
      (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤))),
      2 * a + Module.finrank ℚ_[ℓ]
          ((⨅ g : FundamentalGroup s (geometricFiberFinite s),
              LinearMap.ker ((Tate.PrimeAdic.rationalMonodromyRepresentation s
                (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1)) ⊓
            (⨆ g : FundamentalGroup s (geometricFiberFinite s),
              LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation s
                (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1)) :
            Submodule ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ)) ≤
        Module.finrank ℚ_[ℓ]
          (⨅ g : FundamentalGroup s (geometricFiberFinite s),
              LinearMap.ker ((Tate.PrimeAdic.rationalMonodromyRepresentation s
                (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1) :
            Submodule ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ))

end Langlands.AbelianScheme
