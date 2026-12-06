# Separation on the norm-one quotient of a standard block Levi

Let \(M\) be the standard Levi of \(\mathrm{GL}_n\) with block sizes \(d_i+1\)
over a number field \(F\). The statement concerns a continuous,
left \(M(F)\)-invariant function on \(M(\mathbb A_F)\) with vanishing proper
parabolic constant terms. Assume its restriction to the norm-one rational
quotient is square integrable. If the restriction pairs to zero with every
product of coefficients of split-centre-trivial cuspidal operator
realizations on the individual blocks, it vanishes almost everywhere on
that quotient.

The proof transports the restriction through `blockLeviNormOneQuotientEquiv`.
The quotient measure becomes a positive finite multiple of the product
measure by `blockLeviNormOneProductMeasure`. Fubini applied to the squared norm
gives square-integrable coordinate slices for almost every choice of the other
coordinates. The formula for single-block inclusion identifies such a slice
with the norm-one restriction of a continuous rational-invariant adelic
function on the block. The cusp condition passes to this function by
`adelicBlockLeviSliceCuspidality`. The theorem
`adelicNormOneCanonicalCuspidalClass` then supplies the canonical cuspidal class
representing its slice.

The positive measure factor transfers the zero pairings to the product
measure. The theorem `generalLinearNormOneBlockSeparation_ae` proves vanishing
there, and the same measure comparison transfers the almost-everywhere
vanishing back to the Levi quotient.
