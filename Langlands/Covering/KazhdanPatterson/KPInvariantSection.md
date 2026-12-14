# An equivariant section near the identity

Let $R$ be a finite-dimensional semisimple algebra over a characteristic-zero nonarchimedean local field $F$, with its module topology. Consider a locally split central extension of $R^\times$ given by a cocycle with coefficients in a commutative group killed by $n$, where $n\ne 0$ in $F$.

`KPInvariantSection` records a continuous section over a conjugation-stable set that is clopen in the entire algebra. Its projection is the inclusion into $R$, so the set consists of units. Conjugation by each lift acts on the section through conjugation by its projection. The definition imposes no multiplicative property on the section.

`kpInvariantSection_one` gives such a section with domain containing one. The construction combines two exponential coordinates and a shrinking argument.

* `invariantExponentialDomain` makes the exponential an open embedding on an invariant neighborhood of zero, using translation by one to pass from the exponential minus one to the exponential. Intersect with the open domain of `exists_coverExponentialChart`. The image of this intersection is open and contains one. Equivariance of the lifted chart, followed by projection, shows that this image is invariant.
* `kpInvariantClopenAtOne` shrinks any such open set $V$. By `lieAlgebraConjugationDomain`, some invariant clopen neighborhood $S$ of zero is contained in the conjugation saturation of a compact set $K$. The tube lemma gives a nonzero scalar $a$ small enough that $1+aK\subseteq V$. Invariance then gives $1+aS\subseteq V$, and this neighborhood is clopen.
* On the smaller neighborhood the inverse of the base exponential is continuous. Composing with the lifted chart gives the section. Injectivity of the base exponential identifies the inverse at conjugate points, so equivariance descends to the section.
