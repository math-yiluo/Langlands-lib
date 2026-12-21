# Equations on elliptic coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.4.11(1)–(3) describe tuples of test classes with coordinates for all
relevant pairs. I.5.7(3)–(5) (p. 135) give relations on distributions with
only the elliptic coordinates. Here one can eliminate the extra coordinates
before dualizing. This gives the three families of relations directly.

## From extended tuples to elliptic tuples

For the [simultaneous diagram](../SimultaneousTransfer.md) $D$, an
`Occurrence` of $i$ is an elliptic coordinate with top label $i$ or a Levi
embedding with pair label $i$. Its `atPair` map $R_a$ is the projection or
the projection followed by restriction. An irrelevant Levi gives a separate
map `atIrrelevant`. For a tuple $y$ of elliptic test classes the equations
`equationMap` are as follows, with $P_i$ the
[average](Averaging.md) for the finite automorphism image of $i$.

1. Every irrelevant restriction vanishes on $y$.
2. $(1-P_i)R_a y=0$ for each occurrence $a$ of $i$.
3. $P_i(R_a-R_b)y=0$ for each two occurrences of $i$.

`equation_projection` checks these conditions on the projection of a
simultaneous tuple. With coverage, `projected_iff_equations` proves the
converse. For each $i$ choose an occurrence $a$ and define $x_i=P_i R_a y$.
The last two equations give $R_b y=x_i$ for every occurrence $b$, including
the top ones. These classes are fixed, satisfy the restriction equalities,
and project to $y$. The first equation supplies the irrelevant condition.

## The three families on forms

`relations` takes subspaces of forms $W_i$ on relevant pairs and $U_{e,r}$
on irrelevant Levis. On the dual of the elliptic tuple space it sums

* the transposed irrelevant restrictions applied to $U_{e,r}$,
* $R_a^*$ applied to the noninvariant summand of $W_i$, including the
  identity Levi,
* $(R_a^*-R_b^*)$ applied to the invariant summand of $W_i$.

The summands here use the images of the two dual projections. For the
interpretation inside $W_i$ one uses stability under automorphisms.
`difference_induction` gives the indicated difference by linearity. There is
no requirement that $a,b$ come from distinct elliptic data, in accordance
with the remark following I.5.7(5). `relations_eq_iSup` identifies this sum
with the sum of the images under the transposes of the equation maps.
`relations_le_ker` follows by evaluating these images on a transfer with
range contained in `projected`.

These arguments use neither a support hypothesis nor finiteness of the
embedding sets. `finiteOccurrence` and `finiteEquation` separately give
finiteness when the relevant and irrelevant embedding lists are finite.
The converse kernel inclusion for prescribed support requires a localized
image argument as in I.5.8–9.
