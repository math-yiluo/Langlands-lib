# The root cover for the difference and the second transfer factor

For maximal tori identified by $f:U\simeq T$ in connected reductive groups
$H,G$, work over a common splitting field $K$. Let $R$ be the absolute roots
of $T$ in $G$ and $S$ the complement in $R$ of the roots brought over from
$H$. The statement needs only the specified isomorphism of tori. In the
endoscopic application it is the one used to compare matching elements.

`CoverDatum.ofRootSet` makes a cover datum from a stable root set by using
the individual roots as indices and labels. Negation acts freely since the
character lattice is free and zero is excluded. For a tuple $x$ above
$\delta=f(\gamma_H)$, `CoverDatum.IsTupleLift` prescribes the coordinate of
a representative in the fibre product over $\delta$. For the chosen root
$\alpha$ of each signed orbit take $x_\alpha$ in the symmetric case and
$\alpha(\delta)$ in the asymmetric case.

`DifferenceCoverStatement` assumes `ComparisonRootsStatement`. It asserts
stability of $S$, restriction of the $\chi$-data to the resulting datum,
and preservation of continuity. With continuous data and the character
formulas for that datum, the genuine character exists uniquely. For $a$-data
on $R$ and points regular on $S$, there exists a tuple whose differences
are the prescribed $a$-data. Every tuple has a unique representative in the
fibre product satisfying the coordinate prescription. Its image with sign
$1$ projects to $\delta$. Its signed-orbit product equals `tupleChi`, the
product over Galois orbits. On adjoining any sign $e$, the genuine character
with this formula evaluates to $e$ times that product. When the symmetric
coordinate differences are the prescribed $a$-data, evaluation with sign
$1$ gives `deltaIIOf`.

This is the $\Delta_{II}$ calculation in Kaletha, *Covers of reductive groups
and functoriality*, arXiv:2209.14357v2, §4.1 p. 55 and proof of Proposition
4.5.1 p. 66. The representative convention and character formula use
Kaletha's paper on double covers of tori, Remark 3.1.3 and Definition 3.2.1
(pp. 1238, 1240–1241). The two ordinary Galois orbits in an asymmetric
signed orbit contribute a single ratio because the opposite characters
are inverses. This explains the use of the root value in `IsTupleLift`.
