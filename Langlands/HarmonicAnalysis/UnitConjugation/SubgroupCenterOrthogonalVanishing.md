# Subgroup orbital vanishing on the trace complement

Let \(A\) be a finite-dimensional semisimple algebra over a characteristic-zero
field, with its module topology. Write \(A=\mathfrak z\oplus V\), where
\(\mathfrak z\) is the center and \(V\) is its trace-form orthogonal. The predicate
`CenterOrthogonalSubgroupVanishing` on a test \(\beta\) on \(V\) asks that each
product test \((Z,Y)\mapsto \alpha(Z)\beta(Y)\) have vanishing regular orbital
integrals for the subgroup.

To restrict a regular orbitally vanishing test \(f\) to \(V\), write a regular
point as \(Y+Z\). Central translation identifies its orbital vanishing at
\(Y+Z\) with vanishing for the translated test at \(Y\), and \(Y\) is regular.
The translated product test on the orbit of \(Y\) is the scalar multiple
\(\alpha(Z)f\) because the whole orbit of \(Y\) is in \(V\). Linearity of
orbital distributions gives a submodule of such tests. Dilation preserves it
by dilating both factors and compensating with the inverse dilation on the
central factor.

Let \(A\) be a noncommutative finite-dimensional semisimple algebra over a
characteristic-zero nonarchimedean local field. Assume the off-cone density
implication, local summability of regular subgroup orbital Fourier transforms,
and regular subgroup orbital density for every semisimple algebra of strictly
smaller dimension over the field. For each open finite-index subgroup of units
containing the commutator subgroup, `subgroupCenterOrthogonalFourierStability`
proves that this submodule is preserved by Fourier transform on \(V\) for the
restricted trace pairing, a nontrivial continuous unitary additive character,
and any additive Haar measure. Extend a test on \(V\) using a central test with
nonzero Haar integral and use the product Haar measure on \(A\). Apply
`subgroupFourierStabilityFromOffCone` on \(A\), then restrict the transformed
test to \(V\). The trace-form product formula identifies this restriction
with the Fourier transform on \(V\) multiplied by the integral of the
central test. Multiplication by its reciprocal gives vanishing for the
Fourier transform on \(V\).

## Source

Harish-Chandra's *Admissible invariant distributions on reductive p-adic
groups*, notes by Stephen DeBacker and Paul J. Sally Jr. (1999), gives the
central splitting and regular-orbital factorization in Lemma 3.11 and
full-group Fourier and dilation stability in Lemma 3.16. The product Haar
formula and rescaling transfer subgroup Fourier stability on \(A\) to its
trace complement in the approach to Theorem 4.4.
