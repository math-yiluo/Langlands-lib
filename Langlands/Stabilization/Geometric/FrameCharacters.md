# Rational characters across a frame

The regular orbital products in Arthur, *A stable trace formula III*,
§3, pp. 39–41, require comparison of heights when stable conjugacy
changes the component. Heights use rational characters. This module
derives their transport directly from the frame of the multiple group.

For components \(i,j\), `MultipleGroup.CharacterMatch` relates
\(\chi\) on \(G_i\) to \(\psi\) on \(G_j\) if
\[
  \psi(x)=\chi(\psi_{ij}(a)x)
\]
on each test scheme with a geometric base point \(a\), for every
representative of the frame class. Here \(\psi_{ij}(a)\) denotes
the frame isomorphism from \(G_j\) to \(G_i\) on that test scheme.

`exists_match` descends the composite of the frame isomorphism and
the character. The inner change under a Galois automorphism vanishes
after applying the character because its values commute. The lemma
`compatible_postcomp` converts this invariance into the descent
square on base changes. Galois descent of group homomorphisms then
produces the rational character. `comp_eq_of_baseChange_postcomp`
recovers the equality on test points. A change of frame again acts
by inner conjugation and leaves the character unchanged.

Testing equality over the algebraic closure proves uniqueness.
Composition of frame isomorphisms gives reflexivity and transitivity,
and a return transport is inverse by uniqueness. Finally
`CharacterMatch.central` uses the compatibility of the specified
central embeddings with the frame to prove that the two characters
have the same restriction to the common torus.
