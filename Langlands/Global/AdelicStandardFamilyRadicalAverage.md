# Constant terms in rational parabolic quotient integrals

The theorem `StandardParabolicFamily.integrable_and_integral_mul_conj_constantTerm`
replaces the second factor in a pairing over \(R(F)\backslash G(\mathbb A)\)
by its constant term along \(R\). It applies when the first factor is invariant
under the adelic radical of \(R\) and the original pairing is integrable. The
second factor can be a continuous function on the parabolic quotient attached
to any standard parabolic \(Q\) containing \(R\). This is the radical step in
Lapid's mixed pairing identity, *On Arthur's asymptotic inner product formula
of truncated Eisenstein series*, §5.2, p.320.

The proof identifies the intersection of \(R(F)\) with the adelic radical as
the rational radical subgroup. It expresses the constant term as an integral
over a fundamental domain with the normalized radical measure and applies
`integrable_and_integral_mul_conj_radicalAverage`.

The theorem `StandardParabolicFamily.integrable_integral_rationalImage_iff_levi`
specializes the discrete Iwasawa integral to functions invariant under the
adelic radical of \(R\). The parabolic projection takes rational points to
rational Levi points. Applying `integrable_integral_quotient_iff_levi` gives
equivalence of integrability and equality of integrals with the compact
subgroup times the full rational Levi quotient, including the inverse
modulus factor.

The theorem `StandardParabolicFamily.integrable_integral_rationalImage_iff_levi_of_le`
uses the Iwasawa coordinates of \(Q\) on \(R(F)\backslash G(\mathbb A)\)
when \(R\subseteq Q\). The Levi quotient is by the inverse image of \(R(F)\)
in \(M_Q(F)\). The proof uses the rational Levi decomposition of \(Q(F)\)
and \(U_Q(F)\subseteq R(F)\) to identify the rational subgroups in both
factors. This is the change of variables for individual parabolic terms
in Lapid, §5.2, p.320.
