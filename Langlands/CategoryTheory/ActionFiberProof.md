# Counting by the lifts of representatives

`Langlands.GroupoidCardinality.actionFiber` proves
[`ActionFiberStatement`](ActionFiber.md). It abstracts the count over
representatives in Ngô, *Le lemme fondamental pour les algèbres de Lie*
(2010), proof of Proposition 8.2.7, printed pp. 147–149.

Let $N=\ker\pi$ for the surjection $\pi:P\to Q$. Both $N$ and the fibres of
$f:X\to Y$ are finite. Fix a representative $y_s$ of each isomorphism class
$s$ of the target groupoid. Its skeleton is finite by hypothesis, so the
pairs $(s,x)$ with $f(x)=y_s$ form a finite family. Every source object has
an arrow to a family member because a label carrying its image to a
representative lifts along $\pi$.

Fix $(s,x)$. Every arrow from $x$ to another family member stays over $s$,
since its projected label gives an isomorphism of target representatives.
Choose a set-theoretic section $t$ of $\pi$. In `allLifts`, the pair
$(k,q)\in N\times\operatorname{Aut}(y_s)$ determines an arrow with label
$p=k\,t(q)$ and endpoint $p\cdot x$. Equivariance places this endpoint in
the same fibre. Conversely the label $p$ recovers $q=\pi(p)$ and
$k=p\,t(q)^{-1}$. Thus the set of outgoing arrows into the indexed family
has cardinality $|N|\,|\operatorname{Aut}(y_s)|$.

The first part of [`presentation`](GroupoidPresentationProof.md) now gives
finiteness of the source groupoid and its mass as a sum over this family.
Grouping the terms by $s$ gives the contribution

$$
\frac{\sum_{f(x)=y_s} a(x)}{|N|\,|\operatorname{Aut}(y_s)|}
=\frac{b(y_s)}{|\operatorname{Aut}(y_s)|}.
$$

The numerator on the left is $|N|b(y_s)$ by hypothesis, and $|N|$ is
nonzero in the characteristic-zero coefficient field. Summing over $s$
gives the target mass. This argument allows empty fibres and does not
require the acting groups or the object sets to be finite.
