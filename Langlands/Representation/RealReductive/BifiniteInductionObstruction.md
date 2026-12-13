# An obstruction from the Hermitian dual induction

`BifiniteInduction.intertwiner_eq_zero` combines the coefficient transfer and
ray decay lemmas with the leading coefficient argument of
`InducedLeadingCoefficients`. It assumes the coefficient asymptotics statement,
inner type and equality of the zero group with the whole group.

Write $V,W$ for the inductions at $\nu$ and $\eta=-\overline\nu$ respectively,
where the latter parameter gives Langlands data. The Hermitian pairing gives
an isometry $e:V\to W$ which intertwines the compact actions by compact
unitarity. Both directions therefore carry Harish-Chandra vectors to
Harish-Chandra vectors by admissibility. For a proposed intertwiner $T$
into $V$, the coefficient
$$
 \langle eTx,W(g)y\rangle = \overline{\langle e^{-1}y,V(g^{-1})Tx\rangle}
$$
satisfies the required integrability bounds by `memLp_intertwiner` and
inversion invariance of Haar measure on the zero group.

For $Tx\ne 0$, translate $x$ by a compact element to make the evaluation
of $eTx$ nonzero. Choose $y$ with nonzero opposite integral. Admissibility
and compact unitarity give central finiteness and bifiniteness for the
coefficient on the left. If the real part of $\eta$ is positive on the regular
element, `ray_decay` makes the normalized limit zero for every zero Levi
argument. The induced leading coefficient formula then makes the evaluation
orthogonal to the orbit of the opposite integral. Irreducibility of the
inducing representation contradicts its nonvanishing.

The leading limit used here is the one in Borel–Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive Groups*
(2000), IV.4.4(1), printed p. 84. The use of the dual parameter implements
the sign change for an embedding into normalized induction.
