import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.AbelianScheme.Tate.AbelianPrimeAdic
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Separable

/-! # Tate quotients of abelian varieties with potentially semiabelian reduction -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace Langlands.AbelianScheme

/-- Every abelian variety over the fraction field of a strictly Henselian discrete valuation
ring is a Tate quotient of an abelian variety with potentially semiabelian reduction. Let `W`
be a strictly Henselian discrete valuation ring with fraction field `L` and let `A` be an
abelian variety over `L`. There are an abelian variety `J` over `L` and a homomorphism
`f : J ⟶ A` such that

* for every prime `ℓ` invertible in `W` and every algebraically closed geometric point `s`
  of `Spec L`, the map induced by `f` on rational `ℓ`-adic Tate modules at `s` is surjective,
  and
* there is a finite separable extension `L'` of `L` such that, for every discrete valuation
  ring `W'` with fraction field `L'` and a local homomorphism `W → W'` compatible with
  `W → L → L'`, the base change of `J` to `L'` has a Néron model over `W'` whose geometric
  special identity component is an extension of an abelian variety by a split torus. -/
def StrictHenselianPotentialSemiabelianCoverStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))),
    ∃ (J : AbelianScheme (Spec (.of L))) (f : J ⟶ A),
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], IsUnit (ℓ : W) →
        ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L)),
          Function.Surjective (Tate.PrimeAdic.rationalMap (Over.mk s) ℓ f)) ∧
      ∃ (L' : Type u) (_ : Field L') (_ : Algebra L L'),
        Module.Finite L L' ∧ Algebra.IsSeparable L L' ∧
        ∀ (W' : Type u) [CommRing W'] [IsDomain W'] [IsDiscreteValuationRing W']
          [Algebra W W'] [IsLocalHom (algebraMap W W')] [Algebra W' L'] [IsFractionRing W' L']
          [Algebra W L'] [IsScalarTower W W' L'] [IsScalarTower W L L'],
          ∃ N : NeronModel W' L' ((baseChange (Spec.algebraMap L L')).obj J),
            N.HasGeometricSemiabelianReduction

end Langlands.AbelianScheme
