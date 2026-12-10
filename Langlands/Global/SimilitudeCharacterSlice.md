# The multiplier norm kernel as the real similitude slice

Let \(B\) be a finite-dimensional rational algebra with involution \(\sigma\), and
let \(G\) be the affine group scheme of similitudes constructed from a rational
basis of \(B\). Write \(\nu\) for the multiplier character. The continuous
multiplicative equivalence `adelicPointsProductEquiv` identifies \(G(\mathbb A)\)
with \(G(\mathbb R)\times G(\mathbb A_f)\). It specializes the point comparison
in `SimilitudeAdelicGroupPoints` to the group scheme of an arbitrary such
involution and basis.

The lemma `characterUnits_schemeMultiplier` computes the value of \(\nu\) in
any commutative rational coefficient algebra. It uses `SchemeModel.multiplier_points`
and transports global sections of the affine test scheme through the affine
sections isomorphism, as in `ClozelMultiplierNormOnPoints`. Naturality under the
two coefficient projections gives the real and finite components of the
multiplier idele. The real idelic absolute value reduces to the ordinary
absolute value at the unique real place of \(\mathbb Q\). Thus
`characterNorm_schemeMultiplier` identifies the full idelic absolute value
with the product of the real and finite multiplier absolute values.

The equivalence `characterNormOneSliceEquiv` restricts the product comparison
to the kernel of \(g\mapsto|\nu(g)|_{\mathbb A}\) and composes it with
`adelicNormOneSliceEquiv`. The resulting group is the product of the real
absolute-multiplier-one slice with \(G(\mathbb A_f)\). It has the product topology.
Naturality under coefficient extension sends a rational scheme point to its
diagonal in the real and finite factors. The image after passing to the slice is
`rationalSlicePoint`, which gives `map_rationalCharacterNormOneSubgroup`.
