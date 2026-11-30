import Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateProof

/-! # Inertia-invariant augmentation vectors specialize into every abelian kernel -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme

/-- The kernel form of Grothendieck's orthogonality theorem for one Néron model. Let `W` be a
strictly Henselian discrete valuation ring with fraction field `L`, let `A` be an abelian
variety over `L` and `N` a Néron model of `A` over `W`. The proposition says: for every prime
`ℓ` invertible in `W`, every relative identity component `J` of the geometric special fibre of
`N` and every homomorphism `q : J → B` to an abelian variety, and at every geometric point of
`Spec L`, write `V` for the subspace of the rational `ℓ`-adic Tate module of `A` fixed by the
finite étale fundamental group and `I` for the sum of the images of `g - 1` over its elements.
Then every vector of `V ∩ I` is killed by the specialization isomorphism
`NeronModel.inertiaInvariantTateEquiv` from `V` to the rational Tate module of `J`, followed by
the rational Tate map of `q`. -/
def NeronModel.OrthogonalityKernel {W L : Type u} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L] {A : AbelianScheme (Spec (.of L))}
    (N : NeronModel W L A) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W))
    (J : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W)))))
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i))
    (B : AbelianScheme (Spec (.of (AlgebraicClosure (ResidueField W)))))
    (q : J ⟶ B.toCommGroupScheme)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)))
    (v : Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu),
    (v : Tate.PrimeAdic.Rational A (Over.mk s) ℓ) ∈
        (⨆ g : FundamentalGroup s (geometricFiberFinite s),
          LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation s
            (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1)) →
      GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q)
          (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi v) = 0

/-- The kernel form of Grothendieck's orthogonality theorem (SGA 7 I, Exposé IX, 2.4 b)):
`NeronModel.OrthogonalityKernel` holds for every Néron model of every abelian variety over the
fraction field of a strictly Henselian discrete valuation ring. -/
def StrictHenselianOrthogonalityKernelStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))) (N : NeronModel W L A), N.OrthogonalityKernel

end Langlands.AbelianScheme
