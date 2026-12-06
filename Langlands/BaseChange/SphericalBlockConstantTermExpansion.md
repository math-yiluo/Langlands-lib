# Finite spherical expansions of block parabolic constant terms

Let `F` be a `p`-adic field and fix a standard block parabolic of `GL(t + 1, F)` with blocks
of sizes `m i + 1`. `SphericalBlockConstantTermExpansionStatement` states the following for a
test `f` in the spherical Hecke algebra. Its normalized constant term is the Levi function
`L ↦ δ(L)^{1/2} ∫_U f(L u) du`, where `δ^{1/2}` is the parabolic half modulus and `du` is
the radical Haar measure that gives the integral radical points mass one. This function is a
finite sum of products `L ↦ ∏ i, α j i (L i)` of spherical tests on the blocks.
`sphericalBlockConstantTermExpansion` proves it for every spherical test. This is the
finite-tensor form of the standard fact that the constant term along a parabolic maps the
spherical Hecke algebra of the group into the spherical Hecke algebra of the Levi.

The proof realizes the constant term as a Schwartz–Bruhat function on the Levi. It restricts
`f` to the closed parabolic and pulls it back along the product homeomorphism
`parabolicProductHomeomorph`. It then integrates out the radical with `partialIntegral` and
multiplies by the locally constant half modulus. This function is invariant on both sides
under the product of the integral block groups. On the left, the half modulus is one on
integral Levi points, which embed into the integral group. On the right, the Levi point also
moves past the radical by conjugation. The conjugation is `HaarModulus.normalizerConj` on the
radical and preserves the radical Haar measure: it preserves the integral radical points,
which have mass one, so its Haar character `mulEquivHaarChar` is one. Then
`biInvariantPiTensorExpansion` gives the finite expansion. Each factor is read as an element
of the spherical Hecke algebra of its block.

`exists_blockSatakeExpansion` combines the expansion with `satakeBlockConstantTerm`. It
gives a finite family of block spherical tests whose block Satake values compute every Satake
value of `f`. The parameters of each block are restricted to that block's indices.
