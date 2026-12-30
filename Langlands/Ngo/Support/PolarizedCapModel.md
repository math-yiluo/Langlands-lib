# The polarized quotient from a geometric product comparison

`PolarizedCapModelStatement` connects the use of a product cover in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.5, with the
homological lifts in §7.7. It separates the geometric complement
condition from the choice of generators on cohomology.

Consider a bounded constructible action $c:H\otimes A\to A$ on $X$,
a point $x$ and maps $\operatorname{Spec} K\xrightarrow h
Y\xrightarrow g X$. As in `GeometricCapImageStatement`, $X,Y$ have
Noetherian underlying spaces, $Y$ is a strictly henselian local spectrum
and $K$ is algebraically closed of characteristic different from $\ell$.
Use the fibre comparisons at the closed point of $Y$ and at $x$, with
tensor compatibility for the latter. Put $B=h^*g^*A$.

Let $l:W\to h^*g^*H$ be a geometric homology map. The degree $-1$
space $V$ of $W$ is assumed finite-dimensional over
$F=\overline{\mathbb Q}_\ell$. Write $T$ for the degree $-1$ stalk
of $H$ at $x$. Fix a natural comparison from degree $-1$ at the closed
point to `pointDbGrade` after pullback along $h$, giving a map
$j:V\to T$ as in `geometricCapMap`. Take a coefficient pairing $\omega$
on the degree $-1$ sheaf of $H$. Assume a surjection $p:T\to V$ whose
kernel is the radical of a geometric realization of $\omega$ at $x$,
with $pj$ bijective.

Let $P$ be finite-dimensional over $F$ and free over $\bigwedge_F V$
with compatible scalars. Suppose operators $D(v)$ on $P$ act by the
exterior generators. Assume `InvariantCapComparison` for the action on
$B$ precomposed with $l\otimes 1_B$ and these operators. Thus the total
geometric cohomology is the invariant subspace of $P\otimes_F E$ for
a finite group, with $E$ finite-dimensional. The group commutes with
the first-factor operators and each such operator on the invariants
comes from a geometric cap class in $W$ in every degree.

Then there is a radical projection $q:T\to V$ satisfying
`HasCapProductModel`. The ambient total stalk is a retract of a product
with free first factor and projector commuting with the generators.
For each $v$, some lift under $q$ acts via `derivedCap` as the
first-factor generator after embedding the stalk. The conclusion allows
the coordinates on the quotient to change from $p$ to $q$. It assumes
the complement and product comparisons and makes no specialization or
weight assertion.
