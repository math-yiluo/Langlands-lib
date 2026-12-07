# The local Fourier transforms of the trivial and Kummer characters

The module `Langlands.Correspondence.Laumon.LocalFourierTameCharacterProof` proves
`LocalFourierTameCharacterStatement` ([statement](LocalTameFourier.md)) as the theorem
`Langlands.Henniart.Laumon.localFourierTameCharacter`.

The statement is Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), Proposition (2.5.3.1), printed p. 165, for
every compatible local Fourier system `LocalFourierSystem k`. Let `k` be a finite field,
`ℓ ≠ char k` a prime and `ψ ≠ 1` a character of `k` with values in `Q̄_ℓ`.

1. For the trivial line `E`, the transform `F^(0,∞')(E)` is equivariantly isomorphic to the
   constant line `E` on `η'_{∞'}`, the transform `F^(∞,0')(E)` is equivariantly isomorphic to
   `E(−1)` on `η'_{0'}`, and `F^(∞,∞')(E) = 0`.
2. For `n > 0`, a primitive `n`-th root of unity in `k` and a nontrivial character `χ` of
   `Z/n`, the transforms of the Kummer line `K_χ(t)` satisfy
   `F^(0,∞')(K_χ(t)) ≃ K_χ(t') ⊗ G(χ, ψ)` on `η'_{∞'}`,
   `F^(∞,0')(K_χ(t)) ≃ K_χ(t') ⊗ G(χ⁻¹, ψ)` on `η'_{0'}`, equivariantly, and
   `F^(∞,∞')(K_χ(t)) = 0`.

Here `G(χ, ψ)` is the Gauss line of `χ` pulled back from `Spec k`, and "equivariantly
isomorphic" is `IsEquivariantlyIsomorphic`: an isomorphism of modules intertwining the actions
of `Gal(Ω_s/K')`, for `K'` the target end field and `Ω_s` its separable closure, on the stalk of
the transform and on the generic stalk `endGenericStalk` of the comparison complex.

## Proof

The theorem `localFourierTameFiniteCyclesReduction`
([module](LocalTameFourierFiniteCyclesReduction.md)) proves
`LocalFourierTameFiniteCyclesReductionStatement`, the implication

```
FourierFiniteVanishingCyclesStatement → LocalFourierTameCharacterStatement
```

and the theorem `fourierFiniteVanishingCycles` ([module](FourierFiniteCyclesProof.md)) proves
`FourierFiniteVanishingCyclesStatement` ([statement](FourierFiniteCycles.md)), the finite
vanishing-cycles package for Laumon's Proposition (2.3.2.1) and the exact sequence of (2.3.2),
printed pp. 159–160. The proof is the single application

```lean
localFourierTameFiniteCyclesReduction fourierFiniteVanishingCycles
```

The module imports these two modules; all declarations are in the namespace
`Langlands.Henniart.Laumon`. `#print axioms localFourierTameCharacter` lists only `propext`,
`Classical.choice` and `Quot.sound`.
