# Counting residual Whittaker functionals by connected restriction

`residualWhittakerCount` proves `ResidualWhittakerCountStatement` by
applying `ResidualCount.packetCount` to the residual packet. This gives a
packet version of the two restriction cases in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Lemma 2.1.1 and Remark 2.1.2, p. 34. The positive degree hypothesis
excludes the split degree-zero alternative in the signed source.

## Counting individual summands

Write $G$ for the residual group and $H$ for the identity component.
Since $N$ lies in $H$, the same linear forms define the Whittaker spaces
of $\pi_b$ and $\pi_b|_H$, with the character transported to the copy
of $N$ in $H$. This is the equivalence `restrict`.

The selection in the hypotheses gives splittings of the restrictions.
`residualClasses` provides a finite family $C$ of pairwise inequivalent
connected irreducibles and an index $m(b,k)$ identifying the $k$-th
summand of $\pi_b|_H$ with $C_{m(b,k)}$. The proof transports the
inclusions and projections along these identifications in `retag`.
`splitDual` restricts a form to all the summands. Totality of the
projections proves injectivity. For surjectivity, compose the forms with
the projections and sum them. Orthogonality and the retraction identities
recover the prescribed forms on each summand.

Let $A$ consist of the indices of generic members of $C$. The connected
multiplicity bound applies to the inclusions just constructed. Each
summand therefore contributes one dimension for an index in $A$ and zero
otherwise. `lineRank` computes the dimension of the finite product and
also proves finite dimensionality. The desired sum is now
$$\sum_b\sum_k \mathbf{1}_A(m(b,k)).$$

## Finding the common connected representation

The selection includes a family meeting each restriction. Its generic
member is unique. Choose an occurrence of that member and let $d$ be
its index in $C$. The representatives preserving the Whittaker datum in
each coset allow `residualGenericOrbits` to propagate genericity between
any two summands of a fixed restriction. `dualEquiv` transports this
fact between the indices used by the selection and those of $C$.
Consequently if any index in the restriction belongs to $A$, the member
of the selection meeting that restriction is generic. It is the chosen
member, so $C_d$ embeds into the restriction. This argument permits more
than one index in $A$.

## Determinant twist and the index

The sign character $\delta$ has kernel $H$. In `actualTwist` the tests
on the two components split a Schwartz–Bruhat function as $f_0+f_1$.
Multiplying by $\delta$ gives $f_0-f_1$. By the character formula for a
twist, this difference computes the character of $\pi_b\otimes\delta$.
The component trace identity gives the same value for the representation
at the permuted packet occurrence. The kernel is open, and twisting
preserves admissibility and irreducibility. Character separation on the
full group now gives an equivalence with the actual twist. Its restriction
intertwines the actions of $H$ and changes the sign of the action of the
exterior involution $y$. Multiplicity freeness of the packet ensures that
equivalent full representations have the same occurrence.

Conjugation by $y$ defines a continuous involution $c$ of $H$ preserving
Haar measure. Given a nonzero connected map $j$ from $C_d$ to a restriction,
$\pi_b(y)j$ intertwines $C_d\circ c$ with that restriction. At least one
projection onto a summand is nonzero, and hence is an isomorphism by
irreducibility. This is `conjugateSummand`. It gives an index in $A$ for
the conjugate, using propagation within the original restriction. With
the identity conjugation, the same argument applied to the map obtained
by determinant twist finds $C_d$ in the permuted restriction. Thus the
occurrences meeting $A$ are closed under twist. `countSummands` applies
`leviOrbitCount` to these data with index two. The resulting sum counts
both contributions even when they lie in the same full occurrence.
