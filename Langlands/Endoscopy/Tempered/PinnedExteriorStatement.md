# Pinned comparison for the exterior action

`PinnedExteriorStatement` derives `S.ExteriorCell` from rank-one comparisons
on a conjugate parabolic and connected multiplicity one on the residual
group. This is an intermediate implication for AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Theorem 1.8.1(1) on p. 27 and Appendix D.2 on
pp. 181–182. The choice of cells and the normalization follow §2.1,
Lemma 2.1.1(b) on p. 34 and Proposition 2.1.7 on p. 38, §§2.2–2.3
on pp. 39–42, §2.5 on pp. 44–48 and (S1′) in §2.6 on p. 51.

## The comparison on a line

Write $D$ for the original parabolic, $\varepsilon$ for a conjugator
from $D$ to $Q$, and $w$ for a self-lift for $D$. The intertwining
families in `PinnedExteriorLine` have source on $Q$, with the conjugate
of a family $\pi(z)$ through $\tau$. Their lift is the residual lift
$w\varepsilon^{-1}$. After translating the normalized operator at zero
back to $D$, it must equal the specified map $T$.

The signed permutation specifies the inversion set. A list without
repetitions enumerates it, the pair data transport under the permutation,
and the Arthur line $A$ decomposes along this list. The hypothesis
`PinnedLine` compares the evaluations with the pinned rank-one data at a
point in the continuation set. A second line $B$ gives the normalization
$R(z)=B.\mathrm{scalar}(\lambda,z)^{-1}J(z)$ near zero off zero. Its
roots agree with those of $A$ up to permutation. The two lines have
identical punctured germs for $L$ at arguments zero and one and for
$\epsilon$ at argument zero.

The source evaluations use the cell $C'$ and the prescribed inducing
form $\omega$. Both the conjugator and the long element of $C'$ lie in
the compact subgroup of the evaluations. The aligned target at zero
is assumed to have `JacquetValue` on $C$ for $\omega$.

## Application to a signed source

`PinnedExterior` uses one original cell $C$ for all nonzero forms in
the specified subspace. Its long element belongs to the connected
subgroup $H$. For the exterior involution $\delta$ preserving $(U,\chi)$,
take $Q=\delta D\delta^{-1}$ and $C'=C.\mathrm{conj}(\delta)$ with the
image measure. Require an exterior representative, smoothness of the
projected inducing representation, closed parabolic and cell domain,
an open embedding for the cell chart and an open character kernel there.

At a table place the ambient group is even orthogonal and the shifted
component lies outside the plus subgroup. Assume a splitting, positive
residual degree and `S.ConnectedLines` for the residual constituents.
The exterior detector, the bound `Outer.AtMostOne` on each ambient
packet member, full cells for induction and smoothness at each occurrence
are inputs. For every class with nontrivial inducing Whittaker space,
choose a generic realization and the lift represented by the residual
element $(1,S.\varepsilon)$ times the realization's Weyl representative.
Use `P.rootWord e` and the normalized operator of that realization in
`PinnedExterior`. The conclusion supplies the exceptional equations and
the finite residual count required by `S.ExteriorCell`. This permits two
independent forms on one occurrence. Constructing the analytic families,
proving their comparisons and establishing the packet inputs remain
separate hypotheses.
