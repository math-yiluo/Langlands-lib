import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.AbelianScheme.Tate.PrimeMonodromy
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.IsSepClosed

/-! # The toric part of the Tate module in the orthogonality theorem over a strictly Henselian trait -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme

/-- The rank form of the inclusion of the toric part in Grothendieck's orthogonality theorem,
free of duality. Let `W` be a strictly Henselian discrete valuation ring with fraction field
`L`, let `A` be an abelian variety over `L` with Néron model `N` over `W`, and let `ℓ` be a
prime invertible in `W`. Let `t` be a monomorphism from a split torus of rank `μ` to the
geometric special fibre of `N`. At every geometric point of `Spec L`, write `V` for the
subspace of the rational `ℓ`-adic Tate module of `A` fixed by the finite étale fundamental
group and `I` for the sum of the images of `g - 1` over its elements. Then
`μ ≤ dim (V ∩ I)`. -/
def StrictHenselianToricPartRankStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))) (N : NeronModel W L A) (ℓ : ℕ) [Fact ℓ.Prime],
    IsUnit (ℓ : W) →
    ∀ (μ : ℕ)
      (t : GroupScheme.splitTorus.commGroupScheme
          (Spec (.of (AlgebraicClosure (ResidueField W)))) (ULift.{u} (Fin μ)) ⟶
        N.geometricSpecialFibre),
      Mono (CommGroupScheme.hom t) →
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
      (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤))),
      μ ≤ Module.finrank ℚ_[ℓ]
          ((⨅ g : FundamentalGroup s (geometricFiberFinite s),
              LinearMap.ker ((Tate.PrimeAdic.rationalMonodromyRepresentation s
                (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1)) ⊓
            (⨆ g : FundamentalGroup s (geometricFiberFinite s),
              LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation s
                (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1)) :
            Submodule ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ))

end Langlands.AbelianScheme
