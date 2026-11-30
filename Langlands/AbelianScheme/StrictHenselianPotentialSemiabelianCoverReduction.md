# Tate quotients with potentially semiabelian reduction from Jacobians

The module
`Langlands/AbelianScheme/StrictHenselianPotentialSemiabelianCoverReduction.lean`
proves that `StrictHenselianPotentialSemiabelianCoverStatement` follows from
three propositions about abelian varieties and Jacobians. It proves the
implication only; the module proves none of the three propositions.

## `infinite_of_isFractionRing_of_isDiscreteValuationRing`

The fraction field `L` of a discrete valuation ring `W` is infinite.

Proof: if `L` were finite, then so would be `W`, since `algebraMap W L` is
injective (`IsFractionRing.injective`, then `Finite.of_injective`). A finite
domain is a field (`Finite.isDomain_to_isField`), but a discrete valuation
ring is not a field (`IsDiscreteValuationRing.not_isField`).

## The reduction

`StrictHenselianPotentialSemiabelianCoverReductionStatement` is the
proposition

`JacobianQuotientStatement → SurjectiveHomQuasiSectionStatement →
JacobianPotentialSemiabelianStatement →
StrictHenselianPotentialSemiabelianCoverStatement`,

all in the universe `u`, and
`strictHenselianPotentialSemiabelianCoverReduction` proves it. The
hypotheses are:

- `Langlands.AbelianScheme.JacobianQuotientStatement`: over an infinite field,
  every abelian variety `A` receives a homomorphism `f : J ⟶ A` with
  surjective underlying morphism from an abelian variety `J` with the
  Albanese property of a smooth proper geometrically connected curve;
- `Langlands.AbelianScheme.SurjectiveHomQuasiSectionStatement`: over a
  field, a homomorphism `f : A ⟶ B` with surjective underlying morphism has
  `g : B ⟶ A` and `n > 0` with `g ≫ f = n • 𝟙 B`;
- `Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement`: over the
  fraction field of a discrete valuation ring, an abelian variety with the
  Albanese property of a smooth proper geometrically connected curve
  acquires, after a finite separable extension `L'`, a Néron model with
  semiabelian reduction over every discrete valuation ring `W'` with
  fraction field `L'` lying over `W`.

## Proof

Let `W` be a strictly Henselian discrete valuation ring with fraction field
`L`, and let `A` be an abelian scheme over `Spec L`.

1. `L` is infinite, by the lemma above.
2. `JacobianQuotientStatement` for `L` and `A` gives a curve `c : C ⟶ Spec L`
   with `IsSmoothProperCurve c`, a pair `(J, F)` with `IsAlbanese c J F`
   and `f : J ⟶ A` with `Surjective (hom f)`.
3. `SurjectiveHomQuasiSectionStatement` for `f` gives `g : A ⟶ J` and
   `n > 0` with `g ≫ f = n • 𝟙 A`.
4. The abelian variety of the conclusion is `J` and the homomorphism is
   `f`. For a prime `ℓ` invertible in `W`, an algebraically closed field `Ω`
   and a geometric point `s : Spec Ω ⟶ Spec L`, the map
   `Tate.PrimeAdic.rationalMap (Over.mk s) ℓ f` is surjective by
   `Tate.PrimeAdic.rationalMap_surjective_of_comp_eq_nsmul` applied to `g`
   and `n`.
5. The second property of the conclusion, the finite separable extension
   `L'` and the Néron models over the rings `W'`, is
   `JacobianPotentialSemiabelianStatement` applied to `W`, `L`, `C`, `c`,
   `J`, `F` and the two predicates of step 2: its conclusion is the same
   proposition, with the same binders.

The Henselian property of `W` and the separable closedness of its residue
field are not used in the proof. The invertibility of `ℓ` in `W` is not
used either: the quasi-section gives surjectivity for every prime.

The lemma `Tate.PrimeAdic.rationalMap_surjective_of_comp_eq_nsmul` is in
`Langlands/AbelianScheme/Tate/RationalPrimeQuasiSection.lean`.
