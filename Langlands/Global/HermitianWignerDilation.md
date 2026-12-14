# Dilation of Hermitian Wigner tests

`frameStretch t` multiplies the real triple by the scalar $t$ and fixes the
finite triple. For nonzero $t$, applying this operation to the first argument
of the adelic pairing and `frameStretch` with reciprocal parameter to the
second preserves the pairing, by bilinearity of `frameTracePolar`.

For a simple algebra with involution of the second kind and positive $t$,
`phaseWigner_dilation` gives the Wigner transform of `adelicFrameDilation`
by precisely this pair of substitutions. To apply `phaseWigner_change`,
split `frameHaar` as a product using `exists_addHaar_prod_right`. Mapping
the product under the stretch scales the measure by $t^{-d}$, where $d$
is the dimension of the real triple space. This uses `Measure.map_addHaar_smul`
and the measurable embedding formula for integration, so no integrability
assumption on the test is needed for the identity. By
`finrank_real_eq_twice_skew`, the square of the amplitude is $t^d$.

`IsFrameWignerTest.dilation` follows by pulling back the box bound and the
Wigner bound. The inverse growth constant on phase space is the maximum of
$1$, $t$ and $t^{-1}$. Finite support is unchanged. This is the normalized
dilation law for the test space from `HermitianWignerBounds`.
