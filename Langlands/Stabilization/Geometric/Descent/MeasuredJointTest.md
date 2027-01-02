# A common test for two measured presentations

The comparison of unipotent terms in James Arthur, *A stable trace
formula II. Global descent formulas*, §6 (6.6)–(6.9), pp. 79–82, uses
rational representatives in one adelic class. This module gives a linear
algebra criterion for using a single admissible ambient test to extract
two ordinary coordinates in the measured descent of (2.8), p. 25. The
finite lists can in particular be taken from the transfer rows of
*A stable trace formula I. General expansions*, §7 (7.3), p. 94.

Fix an ambient label $e$ with distribution $I_e$ and a measured line
over it in each of two presentations. Each line specifies an ordinary
coordinate whose transported distribution is a nonzero multiple of
$I_e$. For one presentation, `others E` is the set of transported
vectors at all the other indices in $E$. The condition `Aligned` says
that $I_e$ is outside the span of the union of the two sets of other
vectors, taken over the full index sets.

For a quotient with simply connected derived group, `aligned_of_scales`
proves alignment if each vector in the second transported basis is
proportional to a vector in the first. Indeed, uniqueness of the scaled
coordinate in the second basis prevents any other index from mapping
to the selected line. Linear independence in the first basis then
excludes $I_e$ from the joint span.

`joint` assumes alignment, elliptic local variation, admissibility of
$e$, and agreement of the semisimple classes. It gives a test $f$ with
$I_e(f)=1$ killing the two finite lists of other vectors. First take
the annihilator of their finite-dimensional span and normalize a test
there. The measured test-span property puts all the vectors in the
span of the original distributions over the part of $e$. For each of
them `mem_span_iff_finite_tests` gives a finite list detecting vanishing.
Local variation preserves the values of the normalized test on the
union of those lists and $e$. Applied to the difference of the two
tests, finite detection gives the vanishing for the admissible test.
The two chosen coordinates can thus take their respective scale values
even when their orbital measures differ.
