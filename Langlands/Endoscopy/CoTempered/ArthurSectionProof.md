# Naturality at the regular point of an Arthur line

`arthurSectionNaturality` proves `ArthurSectionNaturalityStatement` for
the common-Levi operators described in [ArthurSection](ArthurSection.md).
For an isomorphism $e:\sigma\to\pi$ on the same carrier, the conclusion is
$$
  (F_{Q|D}(D.\mathrm{map}\ e\ f))(g)
    = e\bigl((F'_{Q|D} f)(g)\bigr).
$$
The two `ArthurSection.Regular` hypotheses supply the continuations on
the same line. The proof uses the common scalar factor only on the open
region of convergence, so zero need not lie in that region.

Fix a section $f$, a group element $g$ and a smooth functional $\ell$ on
the target inducing module $\pi$. The map `contragredientMap` pulls $\ell$
back to the smooth functional $\ell\circ e$ on $\sigma$. On every
representative of the quotient, evaluating the mapped section against the
original functional gives exactly the evaluation of the original section
against the pullback. The height is unchanged. Quotient induction gives
equality of the descended scalar integrands. Both integrals have the same
measure and normalizing factor, so the two meromorphic functions supplied
by regularity coincide on the given nonempty open region.

The private lemma `regular_eq` takes the difference of the functions. It has
infinite meromorphic order at a point of the region, hence also at zero by
connectedness of the complex plane. The functions thus agree on a punctured
neighborhood of zero. Analyticity at zero gives continuity there, and
uniqueness of limits identifies the values. The regularity hypotheses
identify these values with the two sides tested against $\ell$.
Closedness of the Levi gives cofinal compact open subgroups by
`Plancherel.StandardIntertwining.compactCofinal`. Together with smoothness
of $\pi$ this allows `smoothBidual_injective_of_compact_cofinal` to turn
equality for every $\ell$ into equality of the vectors.
