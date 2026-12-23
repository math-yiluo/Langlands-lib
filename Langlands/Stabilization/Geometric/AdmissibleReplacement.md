# Admissible tests on a locally finite set of rational parts

In the geometric implication of Lemma 7.2 of Arthur, *A stable trace
formula I. General expansions*, §7, p. 96, the elliptic forms are tested
on functions with admissible support in the sense of §1, pp. 15–16.
`AdmissibleReplacementStatement` isolates the use of this restriction
when a finite place belongs to $S$.

Let $P$ be a set of geometric semisimple parts meeting each bounded
support in only finitely many parts. On the locus of each member of $P$
the Weyl tuple is required to equal the localization of one global
polynomial whose singleton is admissible. Here rationality concerns the
polynomial. No choice of a global group element in each class is required.

For every test $f$ one can then find one admissible test $g$ with
support contained in the support of $f$. The support of $f-g$ is disjoint
from the locus of every part in $P$, and $g$ is stably null if $f$ is.
This simultaneously preserves evaluations of distributions supported
there, including distributions with derivatives. It asserts no condition
on the germs along parts outside $P$.

The local hypotheses are continuity of the coefficient maps on the height
domain, invariance of the tuple under the central torus, compact support
modulo this torus, closure under clopen cuts in the coefficients at the
finite place and detection of stable nullity by forms supported in single
fibres there. The specialization uses `GeometricTests.hecke`. It retains
the continuity and invariance hypotheses and uses the corresponding
instance of `UnipotentLocalizationStatement` and a regular normalization
for the stable orbital integrals. The place used for the cutoff must
already belong to $S$.
