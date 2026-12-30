# Restricting tame parameters to a smooth closed subscheme

Let $K=F^{\mathrm{sep}}$ with valuation ring $O$ and maximal ideal
$\mathfrak m$. Write $D$ for a commutative $O$-algebra, $X$ for a set
with Galois action, and $q$ for a map from $O$-sections of $D$ to $X$.
Fix a tame frame $B$. In the terminology of the
[regular coordinate criterion](FacetOriginParameterCriterion.md),
an element of $D$ has a tame realization if its values come from a
function on $X$ defined over a finite tame extension, with all Galois
translates represented on the sections by regular functions after
undoing the Galois action on values.

`OriginFibre.TameTangentTest B q x` expresses the differential hypothesis
of that criterion at a section $x$. For any map $t:D\to O[\epsilon]$
over $O$ reducing to $x$ at $\epsilon=0$, with $\epsilon^2=0$, suppose
the coefficients of $\epsilon$ belong to $\mathfrak m$ on every element
with a tame realization. The test requires this to hold on all of $D$.

## Restriction

For an $O$-algebra map $\pi:D\to E$, the map on sections sends $y$ to
$y\circ\pi$. In `HasTameRealization.restrict` the function on $X$ and
its group of definition are unchanged. The regular representative of
each translate is simply mapped by $\pi$.

If $\pi$ is surjective, the tangent test at $x\circ\pi$ implies the test
at $x$ on $E$. Indeed, compose a dual-number point of $E$ with $\pi$.
The preceding observation verifies the smallness hypothesis on $D$,
and surjectivity lets us test any element of $E$ by lifting it to $D$.
This is `TameTangentTest.restrict`.

## A residue class with a smooth closed condition

`TameTangentTest.of_smooth_condition` assumes the test at $x$ and
the [Henselian parameter selection statement](../../CommutativeAlgebra/HenselianParameters.md).
Let $P$ be a predicate on sections containing $x$, given by vanishing of
an ideal $J$ with $D/J$ smooth over $O$. The result supplies
[tame parameters](FacetOriginFibre.md) on

$$
q\big(\{y\mid P(y),\quad y(c)-x(c)\in\mathfrak m\ \text{for all }c\in D\}\big).
$$

Pass to $D/J$ and the section induced by $x$. The tangent test descends
by restriction, so the regular coordinate criterion applies there.
Every section of the quotient pulls back to one killing $J$, and every
section killing $J$ factors through the quotient. Surjectivity of the
quotient map identifies the congruence conditions on both sides. Thus
the resulting image is exactly the displayed set.
