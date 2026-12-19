# Proof of the fixed hyperspecial statement

This module proves `IntegralFixedStatement` (module
[`IntegralFixed`](IntegralFixed.md)): for a connected reductive group $G$ over
a characteristic-zero nonarchimedean local field $F$ satisfying
`WaldspurgerGroupBound F G`, a reductive model $M$ of $G$ over
$\mathcal O_F$ with $K = M(\mathcal O_F)$, and an automorphism $\alpha$ of $G$
of finite order prime to the residue characteristic that extends to $M$, every
neutral representative $i : D \to G$ of the fixed subgroup of $\alpha$

1. has a reductive integral model $N$ with a closed subgroup map $N \to M$
   extending $i$ and $N(\mathcal O_F) = D(F) \cap K$, and
2. represents every fixed coset: if $x^{-1}\alpha(x) \in K$ then $x = d k$
   with $d \in D(F)$ and $k \in K$.

These are Waldspurger's Lemma 5.5 (pp. 63–64) and Lemma 5.7(i) (pp. 65–66)
of *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*
(manuscript of 15 May 2006), in the automorphism form of the Library.

## Main declaration

- `integralFixed : IntegralFixedStatement`.

## Proof

The proof is a single application of three Library theorems.

- `integralFixedReduction : IntegralFixedReductionStatement` (module
  [`IntegralFixedReductionProof`](IntegralFixedReductionProof.md)) reduces
  `IntegralFixedStatement` to two premises:
  `FiniteFixedReductiveStatement` and `IntegralFixedCosetStatement`. It
  builds the model $N$ as the relative identity component of the closed fixed
  subgroup scheme of the extension of $\alpha$ to $M$, and obtains the coset
  conclusion from the coset premise applied to that $N$.
- `Langlands.Geometry.Building.finiteFixedReductive :
  FiniteFixedReductiveStatement` (module
  [`FiniteFixedReductiveProof`](../../Geometry/Building/TameDescent/FiniteFixedReductiveProof.md))
  supplies the first premise: for a finite group of order invertible in a
  field acting on a connected reductive group, a closed fixed-point
  representation is smooth with connected reductive identity component
  (after Prasad–Yu, *On finite group actions on reductive groups and
  buildings*, Theorem 2.1, which works over an algebraically closed field).
- `integralFixedCoset : IntegralFixedCosetStatement` (module
  [`IntegralFixedCosetProof`](IntegralFixedCosetProof.md)) supplies the
  second premise, Waldspurger's Lemma 5.7(i) for a given reductive closed
  integral model of the neutral fixed group.

The theorem is `integralFixedReduction finiteFixedReductive integralFixedCoset`,
in every universe `u`.
