# Concentration of the finite-trait vanishing cycles in degree `−1`

The module `Langlands.Correspondence.Laumon.PerverseFiniteTraitVanishingDegree` proves
`PerverseFiniteTraitVanishingDegreeStatement`
([statement](FourierFiniteCyclesReductionStatement.md)) as
`Langlands.Henniart.Laumon.perverseFiniteTraitVanishingDegree`.

The statement: let `k` be a finite field, `ℓ ≠ char k` a prime, `κ` a finite field over `k`,
`a ∈ κ`, and `F` a bounded constructible `ℚ̄_ℓ`-complex on the affine line `A` over `k` with
perverse Weil realization. First pull `F` back along `finiteFourierTargetTrait k κ a` to the
henselian trait `T = Spec (endRing κ)` at the finite point under `a`. Then form the vanishing
cycles of this pulled-back complex on the identity chart of `T`. Their stalk cohomology at
`finiteFourierTargetPoint κ`, the geometric special point, is zero in every degree `n ≠ −1`.
This is the degree calculation that Laumon (1987), (2.3.2), printed pp. 159–160, carries out
for the perverse transform.

## Proof

The proof applies two theorems.

- `perverseFiniteTraitVanishingDegreeSectionsReduction`
  ([module](PerverseStrictTraitSectionsReduction.md)) proves
  `PerverseFiniteTraitVanishingDegreeSectionsReductionStatement`: the statement follows from
  `PerverseStrictTraitSectionsInjectiveStatement`. That module derives injectivity of
  specialization at the geometric special point in degree `−1`. It then concludes by the
  exact-sequence argument of `perverseFiniteTraitVanishingDegreeReduction`
  ([module](PerverseFiniteTraitVanishingDegreeReduction.md)).
- `perverseStrictTraitSectionsInjective`
  ([module](PerverseStrictTraitSectionsProof.md)) proves
  `PerverseStrictTraitSectionsInjectiveStatement`
  ([statement](PerverseStrictTraitSectionsStatement.md)). Pull `𝓗⁻¹F` back to the strict trait
  `Spec (endStrictRing κ)` at the finite point under `a`. Then restricting sections of this
  pullback to the geometric generic point `Spec (endGenericClosure κ)` is injective.

## Declarations

- `perverseFiniteTraitVanishingDegree : PerverseFiniteTraitVanishingDegreeStatement`, the theorem
  above, in the namespace `Langlands.Henniart.Laumon`.

## References

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (2.3.2), printed pp. 159–160.
