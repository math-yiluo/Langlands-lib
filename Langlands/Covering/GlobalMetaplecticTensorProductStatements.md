# Statements on the global metaplectic tensor product

The module `Langlands.Covering.GlobalMetaplecticTensorProductStatements` states, for a general
topological group over `GL_r(𝔸_K)` and under explicit hypotheses, the properties of the
construction of `Langlands.Covering.GlobalMetaplecticTensorProduct` that Takeda establishes for
the Kazhdan–Patterson covers. It defines one helper predicate, five statements and their
conjunction `GlobalMetaplecticTensorProductStatement`. The statements are `Prop`-valued
definitions; this file proves none of them.

All declarations are in the namespace `Langlands.Covering.GenuineAutomorphic`.

## Setting and notation

`E` is a topological group with a homomorphism `p : E →* AdelicGL K r` for a number field `K`,
`B : BlockShape r` an ordered block shape `r = r_1 + ⋯ + r_k`, `n` a natural number and
`s : RationalGL K r →* E` a lift of the rational points (`hs : p.comp s = AdelicGL.rational K r`).
From `Langlands.Covering.GenuineBlockCovers`: `M̃ = coveredLevi p B`, the block covers
`GL̃_{r_i}(𝔸) = coveredBlock p B i`, `GL̃^{(n)}_{r_i}(𝔸) = coveredBlockPowerSubgroup p B n i`
(determinant an `n`-th power of an idele), Takeda's `H_i = coveredBlockRationalPowerSubgroup`
and `H = coveredLeviRationalPowerSubgroup`, and the ordered product
`coveredBlockProduct p B n s hs : (∀ i, H_i) → H`, `(h_i)_i ↦ h_1 ⋯ h_k`. From
`Langlands.Covering.GlobalMetaplecticTensorProduct`: `blockRestrictionTensor` (the span
`V_{σ_1} ⊗ ⋯ ⊗ V_{σ_k}` of the functions `(h_i)_i ↦ ∏ φ_i(h_i)` on `∏ H_i`),
`metaplecticTensorRestriction` (`σ`, the functions on `H` whose pullback along the ordered
product lies in that span), `metaplecticInducedFunctions` (`Π`, the functions `Φ` on `M̃` that are
continuous, of finite level and with smooth archimedean slices relative to the restriction of `p`
to `M̃`, and such that every `h ↦ Φ(h m)` lies in `σ`) and `leviCuspidalFunctions`. Thus `Π` is
taken here in its scalar realization: the functions `f̃(m) = f(m)(1)` of Takeda's (3.13), for the
maps `f : M̃ → V_σ` with `f(h m) = σ(h) f(m)`, with the regularity conditions imposed on `f̃`.
The page of `Langlands.Covering.GlobalMetaplecticTensorProduct` compares this with smooth
induction: the regularity conditions are smoothness of `f̃` on `M̃` when `p` is continuous and
open with discrete kernel, as for a local homeomorphism, and in Takeda's setting, where `n > 0`
and `H` contains the identity component of the part of `M̃` lying over `M(K_∞)`, the scalar
realization is the image of the smooth induced representation whenever `V_σ` carries a topology
in which the orbit maps of that component are smooth. The statements below concern the scalar
realization only.

## Block commutation

`HasPowerBlockCommutation p B n` holds when, for distinct blocks `i ≠ j`, every element of
`GL̃^{(n)}_{r_i}(𝔸)` commutes in `M̃` with every element of `GL̃_{r_j}(𝔸)`.

For the Kazhdan–Patterson covers this is the vanishing of a Hilbert symbol. Locally, lifts of
`g` in block `i` and `h` in block `j ≠ i` have as commutator the power `2c + 1` of the `n`-th order
Hilbert symbol of `det g` and `det h` (Banks, Levy and Sepanski, §3, Theorem 11; the theorem
`Langlands.KazhdanPatterson.ambientCrossBlockCommutator` in the module
`Langlands.Covering.KazhdanPatterson.CrossBlockCommutator`), and the symbol of an `n`-th power is
trivial. Takeda states the pointwise commutation
of the blocks `GL̃^{(n)}_{r_i}` and `GL̃^{(n)}_{r_j}` (Takeda 2016, Lemma 3.1); the property here is
the stronger commutation with the whole block `GL̃_{r_j}(𝔸)`, which is what makes the lifted
rational points of one block commute with `GL̃^{(n)}` of another. The module does not prove it
for any cover; the statements below take it as a hypothesis.

## The statements

- `CoveredBlockProductStatement` (Takeda 2017, (3.10); Takeda 2016, Lemma 3.2 and (5.1)): under
  `HasPowerBlockCommutation p B n`, the ordered product `∏_i H_i → H` is multiplicative, and if
  moreover `0 < r` and `p` is surjective it is surjective.

  Under the commutation hypothesis the generators of `H_i` and `H_j` commute for `i ≠ j` (the
  lifted rational points of different blocks commute because `s` is a homomorphism), which gives
  multiplicativity. For surjectivity, a lift of the rational Levi is the product of the lifts of
  its blocks, an element of `M̃^{(n)}(𝔸)` is a product of elements of the `GL̃^{(n)}_{r_i}(𝔸)` up
  to an element of the kernel of `p`, and this kernel lies in `GL̃^{(n)}_{r_1}(𝔸)`. The hypothesis
  `0 < r` excludes the empty block shape, for which the ordered product is constant.

- `BlockRestrictionTensorDescentStatement` (Takeda 2016, Proposition 5.2): suppose that the
  kernel of `p` is the image of an injective homomorphism `ι : A →* E` with central image, and
  that every function in each `V i` is genuine (`IsGenuine`) for the restricted embedding
  `coveredBlockCoefficient p B ι hι i` and a character `ε`. Then every function `F` in
  `blockRestrictionTensor p B n s hs V` is `G ∘ coveredBlockProduct p B n s hs` for some function
  `G` on `H`.

  Two tuples with the same ordered product have the same block coordinates, so they differ by a
  tuple `(ι a_i)_i` of central kernel elements with `∏ a_i = 1`; on a product of genuine
  functions this changes the value by `∏ ε(a_i) = 1`. No commutation hypothesis is needed.

- `MetaplecticTensorRestrictionRationalInvariantStatement` (Takeda 2017, p. 213; Takeda 2016,
  Proposition 5.2): if `0 < r`, `p` is surjective, `HasPowerBlockCommutation p B n` holds and every
  function in each `V i` is left invariant under the restricted rational lift
  (`IsRationalInvariant` for `coveredBlockRationalLift p B s hs i`), then every `G` in `σ` satisfies
  `G(x h) = G(h)` for every `h ∈ H` and every `x ∈ H` lying over `s γ` with `γ` in the rational
  Levi `B.leviSubgroup K`.

  With the ordered product surjective and multiplicative, `x h` is the product of the blockwise
  products, and a product of left invariant functions is left invariant.

- `MetaplecticInducedFunctionsAutomorphicStatement` (Takeda 2017, (3.13), `Π ⊆ A(M̃)`): suppose
  that `E` is a topological group, `p` is a surjective local homeomorphism, `0 < r`, `0 < n`,
  `HasPowerBlockCommutation p B n` holds, and each `V i` is contained in the smooth genuine
  automorphic forms `smoothGenuineAutomorphicForms` on `GL̃_{r_i}(𝔸)` for the restricted
  coefficient embedding of `ι : A →* E`, a character `ε` and the restricted rational lift. Then
  `metaplecticInducedFunctions p B n s hs V` is contained in `smoothGenuineLeviAutomorphicForms`
  of `Langlands.Covering.GenuineLeviAutomorphicForms` for `coveredLeviCoefficient p B ι hι`, `ε`
  and `s`.

  Takeda calls the map `f ↦ f̃` into the automorphic forms on `M̃(𝔸)` obvious. The expected route
  is as follows. `H` is normal in `M̃` with abelian quotient, read off from the block
  determinants. For an open compact subgroup `K_f` of the finite adelic points fixing `Φ ∈ Π`,
  the double coset space `H \ M̃ / K_f` is finite: it is a quotient of a product of copies of
  `𝔸^× / K^× (𝔸^×)^n det(K_f)`, a quotient of a ray class group because `(K_∞^×)^n` contains the
  identity component of `K_∞^×` (this uses `0 < n`). On each double coset `H m_j K_f`, `Φ` is a
  right translate of a fixed function `G_j ∈ σ`, so genuineness, left invariance under the
  rational Levi (the previous statement), finiteness under the centre of the Levi enveloping
  algebra and uniform moderate growth reduce to the same properties of the block functions,
  with the height of a block bounded by the height of the block-diagonal matrix. Lifting
  archimedean one-parameter subgroups through the local homeomorphism `p` places them in
  `M̃^{(n)}(𝔸) ⊆ H` and identifies the derivatives of `Φ` with blockwise derivatives.

  The finiteness step uses `0 < n`. For `n = 0`, `GL̃^{(0)}_{r_i}(𝔸)` is the preimage of the
  determinant-one block, the block determinants of the elements of `H` are rational, so that
  `|det h_1| = 1` for `h ∈ H` by the product formula, and `H \ M̃ / K_f` is infinite. Then `Π`
  is stable under multiplication by `m ↦ F(|det m_1|)` for every smooth function `F` on
  `(0, ∞)`, whatever its growth.

- `MetaplecticInducedFunctionsCuspidalStatement` (Takeda 2017, Proposition 3.14, cuspidal part):
  with `[IsTopologicalGroup E]`, `[CompactSpace (AdeleQuotient K)]` and lift families
  `U i : UnipotentLiftFamily (coveredBlockProjection p B i) (coveredBlockRationalLift p B s hs i)`,
  if each `V i` is contained in `cuspidalFunctionsImage (U i)` of
  `Langlands.Covering.GenuineCuspForms`, then `metaplecticInducedFunctions p B n s hs V` is
  contained in `leviCuspidalFunctions p B s hs U`.

  Both spaces are defined through `IsCuspidal` of `Langlands.Covering.GenuineConstantTerms`, which
  tests the constant terms along the standard maximal block parabolic subgroups of `GL_{r_i}`,
  indexed by the two-block shapes `r_i = a + b` with `a` and `b` positive. The statement thus says:
  if the constant terms of the functions in each `V i` along these maximal block parabolic
  subgroups vanish, then for every `Φ ∈ Π`, every block `i` and every `m`, the constant terms of
  `x ↦ Φ(x m)` along the standard maximal block parabolic subgroups of `GL_{r_i}` vanish. This is
  the computation in Takeda's proof: a lifted unipotent element of block `i` has determinant one
  and lies in `H`, so for `Φ ∈ Π` the constant term of `x ↦ Φ(x m)` along a block shape of
  `GL_{r_i}` is a linear combination of constant terms of functions in `V i`. The statement needs
  no further hypothesis.

`GlobalMetaplecticTensorProductStatement` is the conjunction of these five statements, in this
order.

For Takeda's covers, the passage from these maximal block parabolic subgroups to all proper
parabolic subgroups of `M` is the cuspidality comparison on the page of
`Langlands.Covering.GlobalMetaplecticTensorProduct`: within a block, vanishing along the standard
maximal block parabolic subgroups gives vanishing along all proper parabolic subgroups of
`GL_{r_i}`, and the constant term along a proper parabolic subgroup of `M` is an iterated integral
over the blocks. With that comparison, the last two statements give Takeda's inclusion of `Π` in
the cusp forms on `M̃(𝔸)` for cuspidal `π_i`; the comparison is not formalized.

## What the file does not contain

The file does not prove its statements, and it states nothing on irreducibility: Takeda's
complete reducibility of `σ` (Proposition 3.11), the existence of irreducible subrepresentations
of `Π(τ_ω)` (Propositions 3.16 and 3.20), Lemma 3.17 on the central character of `τ`, and the
square-integrability and unitarity parts of Proposition 3.14 are not stated in it.

## Sources

- S. Takeda, “Remarks on metaplectic tensor products for covers of GL_r,” Pacific J. Math. 290
  (2017), 199–230: the global construction, p. 211 (PDF p. 14); (3.10) and the descent of
  `V_{σ_1} ⊗ ⋯ ⊗ V_{σ_k}`, p. 213 (PDF p. 16); (3.12), (3.13) and Proposition 3.14 with its proof,
  p. 214 (PDF p. 17). Registered source `takeda-2017-remarks-metaplectic-tensor-products`
  (printed page = PDF page + 197).
- S. Takeda, “Metaplectic tensor products for automorphic representations of GL̃(r),” Canad. J.
  Math. 68 (2016), 179–240: Lemmas 3.1 and 3.2, p. 194 (PDF p. 16); (5.1) and Proposition 5.2,
  pp. 215–216 (PDF pp. 37–38). Registered source
  `takeda-2016-metaplectic-tensor-products-automorphic-gl` (printed page = PDF page + 178).
- W. D. Banks, J. Levy and M. R. Sepanski, “Block-compatible metaplectic cocycles,” J. reine
  angew. Math. 507 (1999), 131–163, §3, Theorem 11, pp. 156–158 (PDF pp. 26–28): the commutator
  of lifts of elements of distinct blocks. Registered source
  `banks-levy-sepanski-1999-block-compatible`.
  [DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)

## Provenance

Derived. Takeda proves these properties for the Kazhdan–Patterson covers, where
`HasPowerBlockCommutation` holds, `p` is a surjective local homeomorphism whose kernel is the
central group of `n`-th roots of unity, and the `π_i` are automorphic subrepresentations. The
statements isolate the hypotheses each argument uses, for an arbitrary topological group over
`GL_r(𝔸_K)`, in the function-space formulation of `Langlands.Covering.GlobalMetaplecticTensorProduct`.
