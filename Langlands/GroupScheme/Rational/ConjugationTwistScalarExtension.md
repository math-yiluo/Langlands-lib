# Twists by conjugation after a change of base field

Let \(G\) and \(H\) be group schemes over a base \(S\) and \(U\) a cover of \(S\).
A family of local isomorphisms \(\varphi\) from \(G\) to \(H\) on \(U\) has discrepancy a
cocycle \(\xi\) of \(G\) acting by conjugation when, for two points \(x,y\) of \(U\), the
identifications \(\varphi_x\) and \(\varphi_y\) differ by conjugation by \(\xi(x,y)\). In
that case \(H\) is the twist of \(G\) by \(\xi\) through inner automorphisms. This module
shows that the description is stable under change of base.

## Results

* `AutomorphicAction.conjugation_baseChange_act`: for a homomorphism \(i\colon A\to G\) and a
  map of bases \(b\colon S'\to S\), the base change along \(b\) of the action of \(A\) on
  \(G\) by conjugation through \(i\) acts on points as conjugation through the base change
  of \(i\).
* `LocalGroupIso.HasDiscrepancy.baseChange_conjugation`: if \(\varphi\) has discrepancy
  \(\xi\) for the conjugation action of \(G\) on itself, then the base-changed family has
  discrepancy the base-changed cocycle, for the conjugation action of the base change of
  \(G\) on itself.
* `GaloisCocycle.scalarExtensionFamily`: for fields \(L\) and \(K\) over \(F\) and a field
  \(M\) over \(K\) and \(L\) compatibly with \(F\), the family on the cover
  \(\operatorname{Spec} M\to\operatorname{Spec} K\), from the base change of \(G\) to the
  base change of \(H\), obtained from a family on
  \(\operatorname{Spec} L\to\operatorname{Spec} F\) by base change to \(K\) and restriction
  to the point of the pulled-back cover given by \(M\).
* `ConjugationTwistScalarExtensionStatement`, proved by `conjugationTwistScalarExtension`
  (and `GaloisCocycle.scalarExtensionFamily_hasDiscrepancy`): if \(\varphi\) has discrepancy
  \(\xi\) acting by conjugation, then `GaloisCocycle.scalarExtensionFamily φ` has discrepancy
  `GaloisCocycle.scalarExtension ξ` acting by conjugation. In words: the scalar extension to
  \(K\) of the twist of \(G\) by \(\xi\) is the twist of \(G_K\) by the scalar extension of
  \(\xi\).

The statement has no finiteness or Galois hypothesis on the field extensions.

## Proof

`LocalGroupIso.HasDiscrepancy.baseChange` gives the discrepancy of the base-changed family
for the base change of an arbitrary automorphic action. For the conjugation action, the
comparison of points of a base change with points of the original group
(`baseChangePointsEquiv`) is multiplicative and natural in the group, so the base-changed
action sends a pair of points to the conjugate computed in the base-changed group; this is
`AutomorphicAction.conjugation_baseChange_act`, applied with \(i\) the identity. Restriction
of a family and of its discrepancy along a refinement of covers
(`LocalGroupIso.HasDiscrepancy.refine`) then gives the statement on the cover
\(\operatorname{Spec} M\to\operatorname{Spec} K\), since `GaloisCocycle.scalarExtension` is
by definition the same restriction of the base-changed cocycle.

## Origin

This is an internal compatibility of the twisting formalism of the Library. It serves
arguments in which a twisted form is studied after extension of the base field, as in the
reduction to a field without extensions of degree two and three in Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.8, printed pp. 386–387 and 393.
