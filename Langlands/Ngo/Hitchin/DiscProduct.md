# Gluing local modifications and twisting globally

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §4.15,
p. 84, glues with the Kostant section on the regular semisimple open and
then twists by a global Picard object. `DiscProduct` constructs the two
underlying gluing functors and their composite with twisting before taking
the quotient. It works with a supplied reference Higgs pair $P$. In the
source this pair comes from the Kostant section.

Use the hypotheses of `DiscPatching` for the corresponding functors, with
chosen coordinates on the finite set of closed points of the smooth
separated curve over a perfect field. Over each test algebra and parameter,
`restrictPair` and `restrictTorsor` take the open component of the patch.

* `PairFactors` is the product over the marks of categories of disc pairs
  of the prescribed characteristic with an isomorphism on the puncture
  from the restriction of $P$. `pairEquivalence` identifies this with
  global pairs equipped with an identification from $P$ on the open.
* `PicardFactors` uses the analogous modifications of `unit`, the trivial
  $J_a$-torsor. `torsorEquivalence` identifies this product with global
  $J_a$-torsors trivialized on the open.

Both equivalences specialize `DiscFrames.equivalence`. The functors
`gluePairs` and `glueTorsors` apply inverse patching to the assembled data.
For a stabilizer evaluation, `productMap` takes a tuple of pair
modifications and a global centralizer torsor to the twist of the glued
pair by that torsor. It uses `picardAction` also on arrows.

These are constructions for a fixed test algebra. The comparison with the
local affine Springer and Picard functors, equivariance for the local
actions, descent to the reduced diagonal quotient and the topological
assertion in Proposition 4.15.1 are separate issues.
