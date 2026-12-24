# Prescribing a transferred constant term off the exceptional set

Mœglin–Waldspurger, vol. 2, X.7.7, pp. 1237–1239, use local tests with
prescribed transferred constant term at a strongly regular auxiliary row.
In particular the non-distinguished local factors in the product on
p. 1239 are normalized to one. Here we consider the local value and
support conditions at a nonarchimedean place of characteristic zero.

Use a continuous invariant parameter $Q$ on the ambient rational points
with values in a zero-dimensional Hausdorff space. The set $X$ of
exceptional parameters is closed. `RegularMatch` requires one rational
match $i$ of the auxiliary row $p$ that is strongly regular both in the
Levi $M$ and in the ambient space $G$, with $Q(j(i))\notin X$ for the
Levi inclusion $j$. `DescentLaws` supplies the Endoscopy inputs for
taking the actual Levi constant term in the specified measures.

`Prescribe` gives, for any open neighborhood $W$ of $Q(j(i))$ and any
$a\in\mathbb C$, a Schwartz–Bruhat test supported over $W\setminus X$
whose orbital class belongs to `Epsilon.tests00` and satisfies
$$
 \sum_{\gamma}\Delta(p,\gamma)z(\gamma)^{-1}
 I^M(\gamma,\omega,f_M)=a.
$$
This is the normalization of X.3.5 (1), p. 1164, with the constant term
as input. The same test simultaneously gives zero for any auxiliary row
whose rational matches are all ambient strongly regular and project
outside $W$ under $Q\circ j$. This assertion does not separate two rows
having the same ambient parameter.

`Detection` gives the `PadicDensity` local condition if every elliptic
row has such a match or has a neighborhood without rational matches.
The first alternative gives a nonzero constant-term form on the allowed
tests. The second gives a neighborhood where the entire auxiliary sum is
empty. These are sufficient geometric conditions. They leave open the
analysis of other rows and the additional simultaneous cuspidality and
character conditions on the global tests of X.7.7.
