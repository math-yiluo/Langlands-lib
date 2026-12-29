# Invariant extension on a height component

The test conventions and conjugation invariance in Arthur, *A stable
trace formula. I. General expansions*, §1, pp. 13–18, motivate this
algebraic criterion. It allows one to use smooth component functions
that arise before the compact average in the induction pairing (1.7)
on p. 22.

Fix geometric tests $T$ and one height component $X$ of index $j$.
Write $a^y(x)=a(y^{-1}xy)$. In the vector space of all complex functions
on $X$ take the two spans
$$
 S=\operatorname{span}\{a:\ \text{`RegularPart` holds for }a\},
 \qquad N=\operatorname{span}\{a^y-a:\ a\text{ satisfies `RegularPart`},\ y\in X\}.
$$
These are `regularSpan` and `innerDifferences`. For a linear form $d$
on $T$, `RespectsInner` at $j$ means $d(f)=0$ whenever $f_j\in N$,
where $f_j$ denotes restriction to $X$. In particular $d$ vanishes if
the restriction is zero. The relations use all smooth component tests
with the prescribed central law and compact support modulo the torus,
even if the functions in a presentation of $f_j$ do not come from $T$.

`RegularConjugationStatement` says that $S$ consists exactly of the
functions satisfying `RegularPart`, is invariant under conjugation and
contains the restriction of every smooth test of $T$ compactly supported
modulo the torus. If every test of $T$ has these last two properties,
then $d$ satisfies `RespectsInner` at $j$ if and only if some complex
linear form $l$ on $S$ satisfies
$$
 l(a^y)=l(a)\quad(a\in S,\ y\in X),\qquad l(f_j)=d(f)\quad(f\in T).
$$
The criterion concerns algebraic extension. It asserts neither continuity
nor uniqueness of the extension.
