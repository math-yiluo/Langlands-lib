# Uniqueness of conjugate parity for an irreducible representation

[Mok, Remark 2.2.2](https://arxiv.org/abs/1206.0882v5) gives uniqueness of parity for an irreducible representation. We work with the bilinear convention of §2.2, for any group with conjugation data $(c,d)$ and finite complex matrix representation $\rho$. Irreducibility refers to the action on the space of column vectors.

Fix a nondegenerate invariant form $B$ and another invariant form $C$, possibly degenerate. `IsInvariantPairing.comparison` is the endomorphism $f$ defined by

$$ B(x,fy)=C(x,y). $$

To prove equivariance, test both sides of $f\rho(g)y=\rho(g)fy$ against $\rho(c(g))z$. Both evaluations give $C(z,y)$, and the test vectors exhaust the space. On an irreducible representation Schur's lemma makes $f$ scalar, proving `IsInvariantPairing.proportional`.

If both forms exhibit parities, the signed transpose identity for $B$ passes to $C$ by proportionality. Comparing this identity with the one for $C$ at a nonzero value gives `HasParity.unique`. The nonzero value exists by irreducibility and nondegeneracy. `HasParity.pull` also transports parity along an arbitrary equivalence of matrix representations, by pulling back the form in both arguments. This last assertion needs no irreducibility.
