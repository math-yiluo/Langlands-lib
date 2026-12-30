# Order comparison for matched parameters

Arthur, *A stable trace formula II. Global descent formulas*, §3, Proposition 3.1(ii)–(iii), pp. 34 and 40–43, and §6, formula (6.4), require an order comparison uniform over a fibre. This module proves it for matched dual parameters with a fixed common torus. The ambient outer classes are described by the fixed Weyl coset criterion and the component factor is the Weyl quotient. Their geometric interpretations by stable conjugacy and the rational component group require further identifications.

## Input

Fix a separated connected reductive ambient group over a number field and a represented connected reductive full centralizer with a common elliptic torus. Fix dual models for both groups and a Galois elliptic triple for the centralizer realized at a point `s` on the torus. A `MatchedPair` gives an ambient Galois elliptic triple realized at a translate of `s` by the dual centre of the centralizer, internal torus identifications for both triples, and a geometric morphism between the endoscopic groups carrying one torus inclusion to the other.

## Proof

`intersection` restricts the ambient endoscopic Weyl group to the descendant Weyl transformations. The inclusion of the connected descendant endoscopic subgroup follows from the geometric morphism by `EllipticPresentation.inner_le`. Members of the intersection fix the translated parameter by the connected centralizer description of the ambient endoscopic dual. They fix the translating element by centrality in the dual of the descendant, so they fix `s` as well.

These facts construct `weyl`. The ambient lift from the common torus gives `aligned`. The equivalences `descendantEquiv` and `ambientEquiv` identify the two Weyl quotients with the outer group of the descendant datum and the specified subset `pairClasses` of the ambient outer group. Substitution in the fixed coset count gives `order` and the reciprocal weight identity `weight`. Although the intersection subgroup can vary, the group of shifts, projection and parameter fibre are definitionally the same as for `base`, where one takes just the connected subgroup. `parameter_eq` therefore compares two possibly different matched pairs by ambient isomorphisms with a fixed descendant Weyl coset.
