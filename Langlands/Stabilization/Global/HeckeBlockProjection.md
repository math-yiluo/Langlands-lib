# Projection of a stable product identity on symmetric tests

`HeckeBlockProjectionStatement` concerns the proper endoscopic terms
in Arthur, *The endoscopic classification of representations*, §3.4,
pp. 149–151, (3.4.8)–(3.4.10), and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv:1206.0882v5,
§4.3, pp. 94–96, (4.3.11)–(4.3.21). It adapts the spherical projection
of Arthur §3.3, pp. 138–144, to an identity given only on symmetric
Hecke tests. The projection selects an entire transferred class.
For example, distinct source labels related by outer automorphisms can
belong to one such class.

## Hypotheses

Fix a stable expansion of a linear form \(L\) with level coefficients
\(U\) and global coefficients \(W\). Let \(q\) send source classes to
ambient classes. It may be a single transfer or a composite.
For the [tensor rows](HeckeBlockComposite.md) write \(j=(d,i)\), with
\(d\) a source class. Write \(T_j(f)\) for the value of the two lower
stable forms on their tensor test. `Total` is the identity

\[
   L(f)=\sum_j T_j(f)
\]

with unconditional convergence for each symmetric test. This is an
input on the stable distributions. It makes no assertion about any
separate component of \(L\).

For each member \(f\) of a spanning set of the symmetric tests,
`Displays` supplies an admissible level \(V\) containing that test.
At this level each tensor value on a symmetric test \(g\) splits as
a finite sum of coefficients \(p_j(g)(a)\), linear in the level test.
Each label \(a\) with nonzero coefficient lies over \(q(d)\), meaning
\(q([a])=q(d)\). One finite set contains all the supports of
\(U_V(f)\) and \(p_j(f)\) at the chosen test, even for infinitely many
indices \(j\). The level and this set can vary with \(f\).

For two labels in this finite set with distinct transferred classes,
`Display.separate` supplies a spherical test whose transforms there
differ. Its convolution preserves symmetry and acts by its transform
on the level coefficients of every tensor. These requirements concern
symmetric tests at the chosen level. The spherical action on \(U_V\)
follows from the given stable expansion.

## Simultaneous projection

Put all the coefficient maps in a family `columns`, with one extra
index for \(U_V\). Say that a scalar function on the labels acts if,
for each symmetric level test, some symmetric level test realizes
the rescaled values of all columns simultaneously. These functions
include constants and are closed under subtraction and multiplication,
by linearity and successive applications.

Fix an ambient class \(c\). For a label over \(c\) and one outside,
normalize a separating transform to take values one and zero. Taking
products constructs a multiplier equal to one at a chosen label over
\(c\) and zero off the fibre in the finite set. Taking the complement
of the product of the complements gives the desired indicator there.
The construction includes empty fibres. No interpolation between two
members of the fibre is needed.

Apply `Total` to the resulting symmetric test. The extra column sums
to the grouped value `Y.component q W c` at \(f\), by the transition
from level to global coefficients. Every tensor contributes its original
value when \(q(d)=c\) and zero otherwise. Restricting the resulting sum
to the fibre proves `Displays.fibre` on the spanning set. This uses
one convergent series and requires no exchange of infinite sums.

With the `Pair` labels, `Displays.products` gives the product expansion
on the spanning set. [The source criterion](HeckeBlockSources.md) uses
the opposite-place identity and nonnegative radius to deduce `Factors`
on the whole symmetric subspace. The lower-degree induction hypothesis
and parameter separation then imply vanishing off the simultaneous
image. The labels, transfer of the level terms and spectral expansion
remain explicit hypotheses.
