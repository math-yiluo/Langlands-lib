# Simultaneous representatives in the open cell

Consider normalized induction of $X$ from $P=MN$ and a second closed
subgroup $U$ normalized by $M$. Assume the hypotheses of the open-cell
unit in `Langlands.Representation.Aubert.General.OppositeCellUnit`, including
compactness of the parabolic quotient, trivial intersection of $P$ with $U$,
and cofinal levels with the $PU$ factorization. Assume that the inverse
half-modulus for $U$ on $M$ is the positive induction half-modulus $d$.
The square of the inverse half-modulus is the inverse modulus, so these
hypotheses give the balance identity of the unit.

Let $q$ be any linear map on the induction invariant by right translation
by $U$. Let a continuous involution $\theta$ of the group preserve $P$ and
$U$. Suppose the linear automorphisms $S$ on induction and $A$ on $X$ obey
$(Sf)(\theta g)=A(f(g))$. The internal lemma `CellMap.representatives`
constructs a linear map $L$ out of $X$ through which all values $q(f)$ for
sections supported on $PU$ can be reached. For each $t$ there is one $y$
with

$$
L(t)=q(y),\qquad L(At)=q(Sy),\qquad
L(mt)=d(m)\,q(\rho(m)y)\quad (m\in M),
$$

where $\rho$ denotes right translation.

First descend $q$ through the trivial-character localization and compose
with `oppositeCellUnit`. Its range theorem gives the desired coverage.
For $t$ and $At$, choose a common sufficiently small compact open level $K$
stable under the involution using `exists_stable_level`. The section of
level $K$ determined by $t$ maps under $S$ to the one determined by $At$.
Indeed on $PK$ this follows from covariance and evaluation on $K$, and
off $PK$ both vanish. Dividing by the volume of $U\cap K$ gives $y$.
The evaluation formula for the unit gives the first two identities. Its
normalized Levi equivariance gives the last one. This form keeps the
representative available when the target of $q$ carries further operators.
