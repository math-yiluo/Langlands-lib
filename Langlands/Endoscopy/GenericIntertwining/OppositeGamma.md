# Opposite gamma factors and Arthur’s rank-one normalization

In AGIKMS v3 §1.7, pp. 24–25, the Weyl normalizing factor is
\(\lambda(w)\gamma_A(0)^{-1}\). After separating the field constant,
one weight with parameter \(s\) contributes \(L(s)/(\epsilon(s)L(1+s))\).
Appendix A.6, p. 151, decomposes the normalized operator into a common-Levi
operator followed by translation. The common-Levi normalizing factor
`rankOneFactor` for this weight is

\[
 r_A(s)=\frac{L(s,A)\epsilon(s+1/2,A,\psi)}
                    {\epsilon(s,A,\psi)L(1+s,A)}.
\]

The common-Levi integral is multiplied by the inverse of the product of
these factors. Translation carries the product of the half-shifted epsilon
values divided by \(\lambda(w)\). Thus the half-shifted values cancel in
the normalized Weyl operator. The calculation below concerns the
common-Levi factors before translation and uses `DualConductors`
(compare Tate, *Number theoretic background*, (3.4.5) and (4.1.6)).

For a continuous Weil–Deligne pair \(A\), `Conventions.gamma` uses the
determinant expression for the gamma factor. `Conventions.half` is the unit
\(\epsilon(s+1/2,A,\psi)\). Both use the same Frobenius, character, measure,
reciprocity and local constants as `rankOneFactor`. At points with
\(L(s,A)\ne 0\) the definitions give

\[
\gamma(s,A)r_A(s)=
\epsilon(s+1/2,A,\psi)\frac{L(1-s,A^\vee)}{L(1+s,A)}.
\]

`gamma_pair` takes \(B\simeq A^\vee\) over the same extension and multiplies
this equality by the corresponding one for \(B,-s\). Bidual evaluation
identifies \(B^\vee\) with \(A\). Finite meromorphic order for the four
shifted Euler factors permits cancellation throughout a punctured
neighborhood of zero, including when an Euler factor has a pole at zero.

Over the base field, suppose \(A\) has a `CenteredDecomposition` into
centered blocks of unitarizable Weil representations. Conjugate duality
on the inertia-fixed monodromy kernels gives equal dimensions. The dual
conductor calculation then includes both the monodromy correction and the
additive conductor. By `epsilon_shift_ratio` the changes from the central
point at \(s\) and \(-s\) are inverse powers of the same residue cardinality.
Thus `half_opposite` holds everywhere and `gamma_opposite` gives the germ

\[
\gamma(s,A)\gamma(-s,B)r_B(-s)r_A(s)
=\epsilon(1/2,A,\psi)\epsilon(1/2,B,\psi).
\]

This leaves the central product explicit. Comparing it with the constants
for the two chosen representatives is a separate step.
