# The connected fixed group of a prime-to-p finite-order automorphism: proof

This module proves `Langlands.Endoscopy.Weighted.primeToFixed`:

```lean
theorem primeToFixed : PrimeToFixedStatement.{u}
```

`PrimeToFixedStatement`, from [`PrimeToFixed`](PrimeToFixed.md), concerns a connected
reductive group `G` over a `p`-adic field `F` of characteristic zero and an automorphism
`α` with `α ^ m = 1`, `0 < m` and `p` coprime to `m`. It asserts that a connected open
subgroup `D` of a representative of the fixed subgroup of `α` exists, and that every such
`D` is a closed connected reductive subgroup of `G` whose rational points form a closed
subgroup of `G(F)`, whose tangent space is the fixed subspace of the tangent map `σ` of `α`
(with `σ ^ m = 1`), and whose topologically unipotent rational points are exactly the
topologically unipotent `α`-fixed points of `G(F)`.

## Proof

The proof is the single application

```lean
primeToFixed_of Langlands.GroupScheme.finiteOrderFixedReductive
  Langlands.GroupScheme.finiteOrderFixedComponent
```

of the reduction `primeToFixed_of`, from
[`PrimeToFixedReduction`](PrimeToFixedReduction.md), which derives `PrimeToFixedStatement`
from two statements about the fixed subgroup of a finite-order automorphism of a connected
reductive group. Its two hypotheses are supplied by the following theorems of the Library:

- `Langlands.GroupScheme.finiteOrderFixedReductive : FiniteOrderFixedReductiveStatement`,
  from [`FiniteOrderFixedReductiveProof`](../../GroupScheme/FiniteOrderFixedReductiveProof.md):
  a closed representative of the fixed subgroup of an automorphism whose order is
  invertible in the field is smooth, with connected reductive identity component
  (Prasad–Yu 2002, Theorem 2.1; Conrad–Gabber–Prasad, Propositions A.8.10(2) and A.8.12).
- `Langlands.GroupScheme.finiteOrderFixedComponent : FiniteOrderFixedComponentStatement`,
  from [`FiniteOrderFixedComponentProof`](../../GroupScheme/FiniteOrderFixedComponentProof.md):
  in characteristic zero, for a prime `ℓ` coprime to the order `m`, a rational point of
  the fixed subgroup whose `ℓ`-th power lies in the identity component lies in it.

The hypothesis `WaldspurgerGroupBound F G` of `PrimeToFixedStatement` is not used.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
