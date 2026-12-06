# The normalized constant term of a spherical test

Let `F` be a `p`-adic field with its canonical topology and fix a standard block parabolic
`P = MU` of `GL(t + 1, F)` with blocks of sizes `m i + 1`. For a test `φ`, the normalized
constant term `normalizedParabolicConstantTerm` is the Levi function

`L ↦ δ_P(L)^{1/2} ∫_U ∫_K φ(k⁻¹ L u k) dk du`,

with the probability Haar measure on `K = GL(t + 1, 𝒪_F)` and the radical Haar measure that
gives the integral radical points mass one.

`SphericalNormalizedConstantTermStatement` states that for a test `f` in the spherical Hecke
algebra the average over `K` is unnecessary. The normalized constant term of `f` is
`δ_P(L)^{1/2} ∫_U f(L u) du`, with the half modulus of the canonical topological data and
the radical Haar measure `orbitalDescentRadicalHaar` on the radical as a subgroup of
`GL(t + 1, F)`. `sphericalNormalizedConstantTerm` proves the statement for every spherical
test.

The proof uses the left and right invariance of `f` under the spherical open subgroup. That
subgroup is the standard maximal compact subgroup (`sphericalOpenSubgroup_eq_integralGL`), so
`f(k⁻¹ x k) = f(x)` for `k ∈ K`, and the probability measure on `K` integrates the constant
away. The measure `orbitalDescentRadicalHaar` is the image of `standardRadicalHaar` under the
identification `unipotentAmbientEquivContinuous` of the two models of the radical. A change of
variables along this image then identifies the radical integrals. The two half moduli agree by
definition, since the local field data of the instances is the canonical data.

`exists_normalizedConstantTerm_satakeExpansion` combines this identity with
`sphericalBlockConstantTermExpansion` and `satakeBlockConstantTerm`. It gives finitely many
spherical tests `α j i` on the blocks such that the normalized constant term of `f` is
`L ↦ ∑ j, ∏ i, α j i (L i)`. The same tests compute every Satake value of `f`: if `ω` is the
Satake character with parameters `z` and each `ωM i` is the Satake character of block `i` with
the parameters of `z` indexed by that block, then `ω f = ∑ j, ∏ i, ωM i (α j i)`.
