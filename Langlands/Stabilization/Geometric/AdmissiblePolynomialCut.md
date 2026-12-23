# Cutting down to an admissible set of polynomial tuples

Arthur, *A stable trace formula I. General expansions*, §1, pp. 15–16,
tests admissibility on the diagonal coefficient vectors integral away
from $S$. For a nonzero polynomial the relevant entry is its trailing
coefficient, the coefficient of the least power with nonzero coefficient.
It must be a unit at every place outside $S$.

`AdmissiblePolynomialCutStatement` is an arithmetic consequence used
for varying admissible tests as in §7, Lemma 7.2, p. 96. Let $S$ contain
all archimedean places and a finite place $v$. Let $C$ be a set of tuples
of local polynomials with a degree bound at $v$. Assume that for every
$n$ the vectors of coefficients of degree $n$ lie in some compact set of
$\prod_{w\in S} F_w$. Then only finitely many polynomials over $F$
localize into $C$ and are integral outside $S$.

Given any finite family $A$ of global polynomials with admissible
localizations, one can select a clopen set of coefficient sequences at
$v$ which contains the projection of $A$ and cuts $C$ down to an
admissible subset. The family $A$ need not lie in the bounds and need
not consist of polynomials integral outside $S$. Separation at one place
uses injectivity on global polynomials. The conclusion gives no separation
of arbitrary local tuples with identical $v$-component.
