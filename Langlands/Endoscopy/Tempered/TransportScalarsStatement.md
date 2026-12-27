# Transporting invariant scalars to a maximal torus

The rescaling in the proof of AGIKMS, Appendix D.3, Lemma D.3.1,
pp. 186–187 uses root scalars on the pinned torus to change coefficients
on a different maximal torus. `TransportScalarsStatement` constructs the
transported family for the torus in a splitting cocycle.

Let $K/F$ be a field extension of characteristic zero and $G$ an affine
group scheme locally of finite type over $F$ with Galois pinning data $d$.
Fix a maximal torus $T$ and a family $b$ of field units on the pinned
roots, invariant under the Weyl group and equivariant for the given
$\operatorname{Aut}(K/F)$ action. Suppose a coefficient family and a
cocycle satisfy `IsSplittingCocycle` for $d$ and $T$.

There is a unit-valued function $B$ on the characters of $T_K$ taking
value $b_j$ on the root transported from $j$ by any conjugating
isomorphism and one outside the image of the transported roots. It is
even under negation and equivariant for $\operatorname{Aut}(K/F)$ on
all characters. The hypothesis on the cocycle supplies a conjugator and
the normalizer cosets used for transport. No existence assertion for
splitting cocycles is needed.
