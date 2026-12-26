# Combining local occurrences

Arthur, *The Endoscopic Classification of Representations*, §3.5, p. 161,
localizes an irreducible representation unramified outside $S$ to a tensor
of irreducibles at $S$ in the argument for (3.5.9). The outside test is
the characteristic function of the outside compact subgroup. The following
derived criterion concerns the vectors used to evaluate this test. Its
content is independent of Haar normalization.

Take a product presentation at $S$, a topologically irreducible unitary
adelic test action $R$, and topologically irreducible unitary local test
actions $P_v$. Identify the product of the place groups at $S$ with the
product of the groups of the $P_v$ by a group isomorphism. Write $i$ for
insertion into the adelic group using the inverse isomorphism.
`OccursSeparately` means that for each $v$ there is a nonzero bounded
linear map $T_v$ from the space of $P_v$ to the space of $R$ with

$$
T_v P_v(g) = R(i(1,\ldots,g,\ldots,1))T_v.
$$

The individual intertwiners need satisfy no conditions at the other places.
Assume in addition that the outside unit subgroup fixes some nonzero vector
of $R$. `HeckeIndividualFactorsStatement` gives `OccursAt`, a nonzero
continuous multilinear map $T$ into that fixed space with

$$
R(i(h))T((x_v)_v)=T((P_v(h_v)x_v)_v).
$$

The criterion follows by applying unitary Schur theory to the space of
bounded intertwiners at each place. Orthogonal projection onto an evaluation
range commutes with the other group factors. This allows one factor at a
time to be added while retaining the outside invariance. Existence of the
individual local factors is a separate hypothesis.
