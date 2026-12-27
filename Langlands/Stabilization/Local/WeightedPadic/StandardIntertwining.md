# Standard intertwining integrals on fixed spaces

`StandardIntertwiningStatement` formulates the rational continuation used
for the individual \(J_{Q\mid P}\) in Waldspurger, *La formule des traces
locale tordue*, arXiv:1205.1100v2, §§2.5–2.7, pp. 36–39. The compact
picture and the weak integral are those of §1.9, p. 21. The measure
conventions for radicals and their intersections come from §1.2, p. 6.
The formulation with a specified quotient measure, arbitrary coordinates
on finite fixed spaces and a relative Laurent fraction is a derived
version. This file states the result.

## Parameters and fixed spaces

Work over a nonarchimedean local field of characteristic zero. Write
\(P,Q\) for the two `SourceLevi` charts `L,Q` and \(U,U'\) for their
radicals on rational points. `CommonLevi` requires equality of the two
scheme maps embedding the Levi, equality of the twisted embeddings on
rational points and a single compact subgroup \(K\).
Use the underlying smooth representation of `τ : TemperedOmega M`.
The twisted action enters the trace separately.

The isomorphism \(e\) identifies the image of the twisted Levi height
with a full lattice \(\Lambda\). For a complex character \(z\) of this
lattice, a section at parameter zero is extended by
\[
 f_z(i(b)uk)=z(e(H_M(b))) f(i(b)uk).
\]
Thus the square root of the ordinary modulus already in the section
appears exactly once. This expression is independent of the decomposition
because projection of \(P\cap K\) to the Levi has compact image.
The chart's Iwasawa measure identity gives full measure to \(PK\).
The product is closed by the chart embedding and compactness of \(K\),
so it covers the group. The same argument applies to \(Q\).

For an open subgroup \(N\), `FlatLevel` says that the height of the Levi
factor vanishes on \(KN\). Consequently restriction to \(K\) identifies
the right \(N\)-fixed spaces of all twists with the fixed space at zero.
The statement includes the existence of such levels for both charts
inside any prescribed open subgroup. This uses local constancy of both
Iwasawa heights and compactness of \(K\). `FixedBlock` requires that
\(i:H\to V_P\) and \(j:H'\to V_Q\) parametrize the entire respective
fixed spaces at zero injectively. The spaces \(H,H'\) are finite
dimensional complex normed spaces.

## Integral, continuation and regular values

`RadicalMeasure` uses `OrbitMeasure` on the group \(U'\) for the closed
subgroup \(U\cap U'\). Its Haar measure and the measure \(\nu\) on the
left quotient satisfy the Weil formula with the given \(du'\). Existence
is part of the conclusion. For any such choice and each \(k\in K\),
`StandardIntegral` prescribes
\[
 (j(Av))(k)=
 \int_{(U\cap U')\backslash U'}(iv)_z(u'k)\,d\nu(u').
\]
It requires an actual function on the quotient taking the prescribed
value at every representative, as in the left quotient convention of
`Plancherel`'s standard integral. Left \(U\)-invariance makes this the
appropriate quotient. `SmoothWeakIntegral.HasIntegral` requires absolute
integrability and the displayed equality after every smooth linear
functional of the inducing representation.

Give complex characters the topology of pointwise convergence. Let \(D\)
be the interior of the set where a single operator on the block realizes
all these integrals. `Continues` requires a Laurent polynomial numerator
\(B\) with operator coefficients and a scalar Laurent denominator \(d\)
with \(D\cap\{d\ne0\}\) nonempty. The fraction \(B/d\) realizes the
integrals throughout this intersection. The statement gives existence,
and uniqueness in the form \(d_2 B_1=d_1 B_2\) on all complex characters.
Indeed the integral determines the operator on the common open region
and Laurent polynomials are determined by their values on any nonempty
open set.

`regular` consists of unitary parameters \(s\) where the denominator is
nonzero and the operator is invertible. Evaluation uses
\(x\mapsto\operatorname{phase}(x,s)\) of `SpectralMeasure`. The statement
asserts that this set is open and dense for each continuation, the
finite-space form of general position in §2.7. The total function
`imaginary` uses Lean's zero inverse at denominator zeros. No intrinsic
regular value of the individual intertwiner is asserted there.

One may choose a `Relative` fraction, meaning that every exponent of
both polynomials projects to zero in the ambient height lattice. This
refines ambient twist invariance. In the integral the height of \(u'k\)
in the ambient group is zero, so the monomials occurring in the integrand
are relative. For an invariant rational function one can keep a single
common projected degree of numerator and denominator with nonzero
denominator component, then divide both by a monomial of that degree.
For such a presentation the statement asserts invariance of `regular`
and of the total function `imaginary` under every projected ambient
imaginary twist. The two directions of the standard operator use this
statement with the two charts interchanged. The cancellation in the
weighted family at zero is a separate question.
