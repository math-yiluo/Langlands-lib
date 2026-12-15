# Reciprocal bounds with a finite component

Let $E$ be a nontrivial finite-dimensional real normed space, $F$ a second-countable locally compact Hausdorff abelian group and $L$ a countable discrete subgroup of $E\times F$ with a fundamental domain of finite additive Haar measure. The name “finite component” refers to the intended use with finite adeles. The group $F$ may be infinite.

`hasSplitLatticePairs` proves `HasSplitLatticePairs L μ`. There are a compact $B\subset F$ and a constant $M\ge1$ uniform over additive measure-preserving closed embeddings $g$ of the product for which every nonzero lattice vector has nonzero real projection after applying $g$. Assign to each nonzero $x\in L$ any real subspace $K_x$ of half the dimension of $E$. Then there are $s\ge1$ and $x,y\in L$ with $x\ne0$, $(gy)_1\notin K_x$, both finite components in $B$, and
$$
s\lVert (gx)_1\rVert\le M,\qquad \lVert(gy)_1\rVert\le sM.
$$

This is a product version of the balanced stretch argument of `HalfSpaceLatticeBound`. Take a compact set of measure greater than the domain mass. Blichfeldt's principle applied to its inverse image gives a nonzero lattice difference whose image lies in the compact difference set. The latter set determines $B$ by projection and a strict upper bound $R$ for Euclidean length in fixed linear coordinates on $E$.

Among nonzero lattice vectors with transformed finite component in $B$ and transformed Euclidean length at most $R$, choose a shortest one $x$. This range is compact by the closed embedding hypothesis and discreteness of $L$. Put $s=R/\lVert(gx)_1\rVert_{\rm Eucl}$. Stretch $K_x$ by $s$ and the orthogonal complement by $s^{-1}$ in Euclidean coordinates. This preserves the product measure by Haar factorization and determinant one. Apply the same compact difference bound to the composition with $g$. If the new vector $y$ had real component under $g$ in $K_x$, its length before stretching would be strictly less than $R/s$, contradicting minimality. The inverse stretch has norm at most $s$. Bounding the norm of the inverse coordinate map gives the estimates in the original norm.
