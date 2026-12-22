# Arrows and essential image of gluing followed by translation

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15, p. 84,
uses the orbit of the Kostant section over the regular semisimple open in
the product formula. This module isolates a groupoid computation behind
that construction. It allows a general reference pair $P$.

`DiscProduct.OpenOrbit` relates restrictions $r$ of pairs and $j$ of torsors
to translations $F_R$ by global torsors. The data are autoequivalences on
the open with natural restriction comparisons, a fully faithful functor $o$
from open torsors to open pairs, and isomorphisms identifying the open
translates of $rP$ with $o(jR)$ and $o(jI)$ with $rP$ for the unit $I$.

Write $G$ for gluing local modifications with the fixed open reference.
`imageIso` identifies $r(F_R GM)$ with $o(jR)$ using the open frame on $GM$.
Full faithfulness therefore gives `frameEquiv` between arrows $g:jR\to jI$
and frames on $F_R GM$. When open pairs form a groupoid, `shift` transports
the patches of this translate along the frame, and `shiftIso` recovers the
translate after gluing. Applying `DiscFrames.intoGlueEquiv` gives `arrowEquiv`.
The same comparison and inverse translation give `inImage_iff` for each $R$.

`PairOrbit` specializes these hypotheses to the curve, coordinates, finite set
of closed points, parameter, groups and stabilizer evaluation of `productMap`.
For any chosen contracted product $D$ of $(B')^{-1}$ and $B$,
`productHomEquiv` first applies `HiggsFiber.twistHomEquiv` and then the
single-translate calculation. Its result is

$$
\operatorname{Hom}(B\cdot GM,B'\cdot GN)\simeq
\coprod_{g:jD\to jI}\operatorname{Hom}(\operatorname{shift}(D,M,g),N).
$$

If both $j$ and $o$ are essentially surjective, `productMap_essSurj` lifts
the restriction of any target through $o$ and $j$ and applies `inImage_iff`.
These results assume the open orbit data. They do not identify the transported
shift with a local action, construct the diagonal quotient, or assert the
geometric conclusions of Proposition 4.15.1.
