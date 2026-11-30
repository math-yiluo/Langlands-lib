# Factorization of the intertwining double cosets of a simple type of kind (a) along simple reflections: proof

The module `Langlands.BushnellKutzko.PositiveDepthTypeHeckeFactorizationProof` proves

`positiveDepthTypeHeckeFactorization : PositiveDepthTypeHeckeFactorizationStatement.{uF, uρ}`.

The statement (module `Langlands.BushnellKutzko.PositiveDepthTypeHeckeFactorizationStatement`)
says: let `F` be a nonarchimedean local field, `n > 0`, and `ρ` a smooth complex representation
of a subgroup `J` of `GL_n(F)` such that `(J, ρ)` is exhibited as a simple type by data of
kind (a) (`IsSimpleTypeData ψF S q e (glRepresentationToAut ρ)`). Let `y ∈ GL_n(F)` have
image in `B_β^× = centralizerUnitGroup S.b` and intertwine `ρ`. Then there are `p` and a list
`s₁, …, s_k`, all with image in `B_β^×`, such that `p` normalizes `J` and intertwines `ρ`;
every `sᵢ` is an involution intertwining `ρ` with `J sᵢ J sᵢ J ∩ I_G(ρ) ⊆ J ∪ J sᵢ J`;
`y ∈ J p s₁ ⋯ s_k J`; and `J (p s₁ ⋯ s_j) J s_{j+1} J ∩ I_G(ρ) ⊆ J (p s₁ ⋯ s_{j+1}) J`
for `0 ≤ j < k`.

## Source

Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73` (PDF page = printed page
+ 12): (1.6.1), printed p. 47; (5.5.4)–(5.5.13), printed pp. 182–186; (5.6.11)–(5.6.14),
printed pp. 191–193.

In the proof of Lemma (5.6.11), BK93 shows that for a reduced word `w = w' s` the
convolution `Ψ[w'] * Ψ[s]` is supported on `J w J`. It passes to the Hecke algebra of the
auxiliary representation `λ'` of `U(𝔅) J¹_M` ((5.5.12)–(5.5.13)), reduces with (1.6.1) to
double cosets of `U(𝔅)`, and proves `U(𝔅) w₁ U(𝔅) w₂ U(𝔅) = U(𝔅) w₁ w₂ U(𝔅)` for lengths
adding up (Lemma (5.6.12)) from the inclusion `w U(𝔅) s ⊆ U(𝔅) w s U(𝔅)` (5.6.13), which it
derives from the Tits system of the Iwahori subgroup `U(𝔅_m)` of `B_β^×` and the length
comparison (5.6.14). The proof here works with `J` and `ρ` directly. It also passes to
`U(𝔅_β)` by (1.6.1), but it replaces the Tits system and the length functions by an explicit
root decomposition of `U¹(𝔄)` with respect to block coordinates, and the reduced words by
ascending words of affine permutations, found by descent on a potential.

## Proof

The theorem is `positiveDepthTypeHeckeFactorization_of_aut` (module
`PositiveDepthTypeHeckeFactorizationTransport`), which transports the factorization from
`Aut_F(F^n)` to `GL_n(F)`, applied to `simpleTypeData_exists_factorization` (module
`SimpleTypeFactorization`), the factorization in `Aut_F(V)`.

The modules used, in dependency order:

- `AffinePermutationWord`: affine permutations of `ℤ` of period `e`; every one is a
  translation times a word in the adjacent exchanges ascending at every letter
  (`AffinePerm.exists_word`).
- `HeckeFactorizationAssembly`: an abstract assembly of the factorization from properties of
  the images of translations and adjacent exchanges under a homomorphism
  (`AffinePerm.exists_factorization`).
- `BlockLevelCalculus`: block gradings of a lattice chain, levels of block endomorphisms and
  monomial elements; the step `H v H s H ⊆ H v s H` along an ascent
  (`BlockGrading.mul_swap_subset`).
- `BlockCoordinates`: block coordinates of a lattice chain over an extension field, their
  block grading and the monomial homomorphism `monF` from affine permutations.
- `RelativeBlockCoordinates`: lifts of layer bases of a chain normalized by `E` are block
  coordinates (`RelativeSplitting.exists_blockCoordinates`).
- `BlockCoordinateFactorization`: the factorization of `D ∩ I` from block coordinates and
  abstract hypotheses (`BlockCoordinates.exists_factorization`).
- `SimpleTypeDataIntertwining`, `CentralizerIntertwiningNormalFormProof`,
  `CentralizerMonomialIntertwining` and the Library theorem `relativeUnitDoubleCoset`
  (BK93 (1.6.1)) supply these hypotheses for a simple type, in `SimpleTypeFactorization`.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
