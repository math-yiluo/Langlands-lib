# The difference of two pushouts

Construction 3.3.1 in Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357v2, pp. 53–54, takes the inverse of the
second summand when comparing two covers. This gives a diagonal kernel
in the presentation by the fiber product of the original covers. The
following statement isolates this consequence for compact kernel maps.

Let $D$ be a central topologically exact extension of $T$ by $K$ with
locally compact Hausdorff topological middle group $A$. Let $K$ and $B$
be compact commutative groups, with $B$ a Hausdorff topological group.
Given two continuous homomorphisms $x,y:K\to B$, write $X,Y,Z$ for the
pushouts along $x,y,x/y$, respectively. Each comes with a map from $A$.

`BaerDifferenceStatement` asserts that there is a unique continuous
homomorphism $\pi:X\times_T Y\to Z$ satisfying `IsBaerDifference` and
carrying the paired image of each $a\in A$ to its image in $Z$.
The predicate requires an open quotient map inducing the identity on
$T$, taking $(i_X(b),i_Y(c))$ to $i_Z(b/c)$ and having kernel exactly
$\{(i_X(b),i_Y(b)):b\in B\}$. In particular the pullback of a genuine
character along this quotient acts by the given kernel character on the
first factor and its inverse on the second.
