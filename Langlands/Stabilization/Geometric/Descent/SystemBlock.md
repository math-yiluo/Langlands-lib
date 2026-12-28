# Rational blocks in a resolved coefficient system

This is an application of the invariant calculation in James Arthur,
*A stable trace formula II. Global descent formulas*, §1, pp. 11–16,
(1.4), to the noncentral orbital case of the descent in §2 (2.8).
It uses the smaller cases of §1, the central projection of *A stable
trace formula I. General expansions*, §2 (2.4)–(2.6), and the elliptic
recursion of I, §7 (7.1)–(7.4). The ambient endoscopic conclusion here
is restricted to quasi-split groups.

## Data and choices

Fix a global central extension, the character of its kernel and a
resolved coefficient system with raw families. Take an ambient problem
in the system and an orbital class \(a\). `SystemBlock` adds membership
of the descendant problem in the same system to `RationalBlock`. The
auxiliary basis is constructed separately at each lift. The original
ambient problem supplies the levels, raw function and coefficients
throughout.

`RationalBlock.SystemInputs` requires the following data.

* The original orbital label is admissible.
* Central projection holds for each nonunipotent elliptic label over
  the same semisimple class. The raw source supplies the unipotent case
  because admissibility depends only on this class.
* For each rational class admitting a bounded representative there is
  one such representative with a system block and `ComparisonInputs`.
  These require local finiteness for the descendant unipotent classes,
  representative ratios and ordinary raw descent with the system's
  descendant raw function.

`SystemSelection` asks that the function \(g\) on rational classes give,
at each such class, the endoscopic value of some block with these local
comparisons. The chosen unipotent coordinate must match the original
orbital form on matching tests. Its value sums the descendant
\(a_{\rm ell}^{H,\mathcal E}\) over the distinct local component
translates and divides by
\(\lvert\bar G_{\bar s,+}(F)/\bar G_{\bar s}(F)\rvert\), for the quotient
image \(\bar s\) of the chosen lift.

## Calculation

`ProjectsOver.onBlocks` transports the projection throughout the
semisimple class. Using `DescendantLevelsStatement` and
`UnipotentRawProjectionStatement`, `rows` applies the measured slice
construction in the adapted basis. The measured rows are complete and
use the original ambient raw function. `eq_value` therefore identifies
the invariant inner sum with the original fibre mass.

For a noncentral semisimple part, `DescendantDimensionStatement` gives
strict decrease of the derived dimension. `SmallerUnipotentComparison`
only asks for equality at admissible extended elliptic unipotent indices
of strictly smaller problems. A strict induction hypothesis gives this
condition by presenting each central datum as the kernel of a quotient.
The support assertions of the recursion extend equality to the full
unipotent basis. The endoscopic and invariant inner sums thus agree.

`selection_iff` characterizes the selections by equality with the raw
fibre masses on classes admitting a bounded lift. `unique` gives a
unique selection vanishing elsewhere. For all sufficiently large \(S\),
uniformly for the given extension, every class with nonzero quotient
weight admits a bounded lift. Hence `eventually_descent` gives

\[
 a_{\rm ell}^G(A.\mathrm{orbital}(a))
     =\sum_{d\mapsto c} i(S,z_d)\,g(d)
\]

for every selection and every family of rational representatives
\(z_d\), with finite weighted support. Here \(c\) is the semisimple
class of the label and the quotient levels are the image levels. When
\(G\) is quasi-split the recursion gives the same identity for
\(a_{\rm ell}^{G,\mathcal E}\). The construction leaves the specified
local comparison, global projection and smaller-case inputs explicit.
