# Logarithmic weights and the split centre

`CanonicalL2LogWeightStatement` applies to a connected reductive group over a
number field with a closed matrix embedding. A measurable function on the adelic
group that is left invariant under \(A_G G(F)\) and square integrable on
\(A_G G(F)\backslash G(\mathbb A)\) becomes square integrable on
\(G(F)\backslash G(\mathbb A)\) after division by a power of the rational
logarithmic height. The two measures are `canonicalMeasure` and
`rationalQuotientHaarMeasure`, respectively.

## Proof

The logarithm of the norm of a rational character is invariant under rational
left translation by the product formula. The matrix height bounds its absolute
value by a constant times `adelicLogHeight`. For a fixed coset, exponentiating
this bound gives a lower bound on the maximum of \(1\) and the matrix source
norm at every representative. When the lower bound exceeds \(1\), it also
bounds the source norm itself, so it passes to the infimum defining
`rationalLogHeight`. For a closed embedding into \(\mathrm{GL}_0\) the adelic
group is trivial and the character logarithm is zero.

Each coordinate character of the canonical central torus has a positive
multiple that extends to a rational character of the group. On the product
of the positive split centre and the norm-one rational quotient, all such
ambient character logarithms depend only on the central coordinate. Applying
the quotient estimate to this finite family gives
\(1+\|x\|\le B\,\sigma_{[G]}(a,y)\), where \(x\) is the logarithmic coordinate
of \(a\).

The product homeomorphism preserves the full rational quotient measure with
the normalized positive Haar measure on the first factor. The norm-one quotient
identifies measure preservingly with the canonical quotient. Invariance makes
the function independent of the central variable in these coordinates. If the
split centre has dimension \(r\), the squared weighted function is bounded by
the product of its squared absolute value on the norm-one quotient and a
constant times \((1+\|x\|)^{-2(r+1)}\). The latter is integrable for additive Haar
measure in \(r\) real coordinates by `integrable_one_add_norm`. Product
integrability and the measure-preserving decomposition give the conclusion
with exponent \(r+1\).

`exists_memLp_logWeight_normalizedLeviSlice` applies the result to each
normalized Levi slice of a square-integrable inducing form at a point of the
maximal compact subgroup. The slice is continuous and left invariant under the
canonical central and rational subgroup of the Levi. Its canonical \(L^2\)
property follows from `memLp_normalizedLeviValue_slice`.

## Provenance

This is a derived estimate using the quotient logarithmic height of Delorme,
*On the spectral theorem of Langlands*, §2, (2.6) and the definition following
(2.7), published PDF p. 8. His definition of \([G]\)-temperedness before
Proposition 3.5, p. 12, uses inverse powers of \(1+\sigma_{[G]}\). The quotient
height is at least \(1\), so adding \(1\) changes each weight by a bounded
factor. The group product
coordinates come from the split-centre decomposition used by Lapid,
*On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
§2 and §8, printed pp. 311 and 328. The proof uses the product measure
in `AdelicFullRationalQuotientProduct` and obtains an integrable reciprocal
power along the split centre from the rational character bounds.
