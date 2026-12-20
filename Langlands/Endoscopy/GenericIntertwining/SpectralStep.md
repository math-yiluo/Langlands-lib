# Normalizing factors along a complex line

This is the scalar calculation of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7
(pp. 24–25), Lemma 2.2.1 (p. 39) and the factorization of §2.3 (pp. 41–42).
It applies after identifying the local coefficient with the prescribed gamma
product. It does not establish that identification.

`RegularL` specifies an entire reciprocal of an $L$-factor, nonzero at one.
`SpectralEpsilon` supplies an entire nonvanishing epsilon factor, which can
be scaled by a constant unit, for example the correction for induction.
For a single graded summand with argument $s=dz$, $d\ne0$, `atom` puts

$$
 B(z)=1/L(s),\qquad P(z)=1/L(1+s),\qquad M(z)=1/L^\vee(1-s).
$$

The dual factor is independent input. For several summands `mul` and
`product` multiply the five pieces $\lambda,\epsilon,B,P,M$ separately.
`coefficient_product` and `normalizer_product` show that forming the two
quotients commutes with this multiplication, including the empty list.
They use the conventions

$$
 C=\epsilon B/(\lambda M),\qquad r=\lambda P/(\epsilon B).
$$

These expressions use Lean's total division. The meromorphic identity in
`cancel` is on a punctured neighborhood of zero. For an atom, the zero set
of the reciprocal is isolated there after the nonzero linear substitution.
Thus $B$ cancels even when $L$ has a pole at zero. Since $M(0)\ne 0$,
$P/M$ is analytic at zero. `product_limit` gives the limit of $Cr$ there.
`ratio_atom` computes it as $L^\vee(1)/L(1)$, and `ratio_product` gives the
corresponding product of regular values. The argument uses no rationality
in a residue-field variable, so the same proof works for archimedean
factors whenever the stated analytic data are supplied.
