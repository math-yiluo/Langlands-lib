# The unit for the split torus with inversion

This module constructs the data of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §§2.1–4, pp. 120–124, for the
[inversion bitorsor](InversionClasses.md). In particular it computes
the normalization before the component divisor in §2.4.

`K_eq` identifies the compact subgroup with the units of the canonical
valuation ring. The sphere of valuation one is open and closed in the
field and is contained in the compact closed unit ball. The embedding
of the group of nonzero elements into the field thus gives openness and
compactness of the subgroup. The twisted origin is one, and inversion
preserves the subgroup, so `unit` is a `TwistedUnit` and its test is the
indicator of this subgroup.

`dg` is Haar measure giving the compact open subgroup mass one. The
connected centralizer is represented by the trivial subgroup. `measures`
proves the quotient compatibility conditions for mass one at its only
point and the transport of `dg` by the canonical quotient homeomorphism.

For the full Levi the height space is zero. The empty root set gives a
single parabolic and the empty product and Gram determinant give
\(\theta_P=1\). For zero heights the regular limit defining `twistedWeight`
is therefore one.

In characteristic zero the differential of inversion is \(-1\), so
\(1-\operatorname{Ad}(\delta)\) acts by two on the Lie algebra \(F\).
`discriminant` computes the determinant on the quotient by its kernel.
The kernel is zero, the quotient has dimension one and the induced map
is multiplication by two. If the residue characteristic exceeds two,
`factor` applies the normalized absolute value of a unit to obtain
\(\lvert D(\delta)\rvert_F^{1/2}=1\).
