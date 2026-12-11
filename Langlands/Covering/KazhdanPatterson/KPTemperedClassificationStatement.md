# The tempered representations of the Kazhdan–Patterson covers

`KPTemperedClassificationStatement` states Proposition 3.17 of Zou, *Local metaplectic
correspondence and applications*: the genuine irreducible tempered representations of the
Kazhdan–Patterson cover `G̃_r` of `GL_r(F)` are exactly the products
`(π̃_1 × ⋯ × π̃_k)_ω̃` of genuine irreducible square-integrable representations `π̃_i` of the
covers `G̃_{r_i}`, and such products are isomorphic exactly when their data agree up to
conjugacy. The product is `IsKPInducedProduct`, the normalized parabolic induction of the
metaplectic tensor product, defined in the module
`Langlands.Covering.KazhdanPatterson.KPInducedProduct`.

This file states the proposition and does not prove it.

## The data

- `F` is a nonarchimedean local field of characteristic zero (`CharZero F`). Zou assumes
  characteristic zero from §3 on (§2.1, "Page 4 of 33"), and Proposition 3.17 is in §3.5.
- `n` is positive, `F` contains a primitive `n`-th root of unity (`hζ`) and `n` is nonzero in
  `F` (`hn`).
- The covers are those of `KPMultisegmentClassificationStatement`, one for each rank `s`:
  `H` is the Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse,
  `K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` for coefficient maps `ψ s` that take the
  value `H⁻¹ x y` on every Steinberg defect, and `G s = (K s).pointwiseMul (determinantTwist H c)`
  is the factor set of the cover of `GL_s(F)` with twist `c`. `D s` is local splitting data for
  the projection of `G s` and supplies the topology of the cover; `ε` is a faithful character
  of `μ_n(F)`. The representations are `KPGenuineSmoothRep (G s) (D s).topology ε`: smooth
  representations on which `μ_n(F)` acts through `ε`, that is, genuine representations.
- Each family `π` of factors is indexed by the blocks of a block shape `B` of `r` with at least
  one block; block `i` has size `B.size i`, and `π i` is a representation of `G̃_{B.size i}`.
  `ω` is a character of the centre of `G̃_r`.

## The two classes of representations

- `SquareIntegrable s π`: `π` is irreducible and, for every Haar measure `μ` on the quotient of
  `G̃_s` by its centre with its Borel σ-algebra, `π.obj.IsSquareIntegrableModuloCenter μ`: for
  some unitary central character, the absolute values of all matrix coefficients are
  square-integrable on that quotient (module
  `Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability`).
- `Tempered s P`: `P` is irreducible and, for every such Haar measure,
  `IsTemperedModCenter P.obj.representation μ`: `P` is admissible and, for some unitary central
  character, the absolute values of its matrix coefficients lie in `L^{2+ε}` of the quotient for
  every `ε > 0` (module `Langlands.Representation.Classification.Tempered`).

These are the square-integrable and tempered representations of Zou's Proposition 3.17, whose
proof uses the definitions through exponents and refers to Ban and Jantzen for covering groups
(Zou, "Page 19 of 33"). They have unitary central characters. The sets `Sqrt(G)` and `Temp(G)` of
Zou §2.1 consist of the essentially square-integrable and essentially tempered representations,
that is, of the twists of these by real powers of `|det|`; Proposition 3.17 concerns the unitary
ones.

## The assertion

1. Let `B` be a block shape of `r`, `π` a family of square-integrable factors and `ω` a character
   of the centre of `G̃_r`. Every `P` with `IsKPInducedProduct hn hA K H c D ε B hB π ω P` is
   tempered. This is Zou's part 1: the product `(π̃_1 × ⋯ × π̃_k)_ω̃` is irreducible and
   tempered. For irreducible factors, a product exists exactly when `ω` is genuine and
   compatible with the factors in the sense of Zou's (2.5),
   `∏ᵢ ω_{π̃_i}(s(λ I_{r_i})) = ω̃(s(λ I_r))` for `λ ∈ F^{×n}`; for an incompatible `ω` there is
   no `P` and the clause says nothing.
2. For `r > 0`, every tempered `P` of `G̃_r` satisfies `IsKPInducedProduct` for some block shape,
   some family of square-integrable factors and some character `ω`. This is the first sentence
   of Zou's part 2.
3. Let `P` and `P'` be products along `(B, π, ω)` and `(B', π', ω')` with square-integrable
   factors. Then `P ≅ P'` if and only if `ω = ω'` and the factors match (`FactorsMatch`): there
   is a bijection `e` from the blocks of `B` to those of `B'` such that `B'.size (e i) = B.size i`
   and `π' (e i)` is weakly equivalent to `π i`, transported along that equality of sizes.
   Weak equivalence is `IsKPWeaklyEquivalent` (Kaplan, Lapid and Zou, Definition 4.2):
   `π' (e i)` is isomorphic to the twist of `π i` by `χ ∘ det` for a character `χ` of `Fˣ`
   with `χ ^ n = 1`.

### Why clause 3 is the bijection of the source

Zou's part 2 says that the tempered representations correspond bijectively to the
`G̃_r`-conjugacy classes of the metaplectic tensor products `(π̃_1 ⊗ ⋯ ⊗ π̃_k)_ω̃` with data as in
part 1, by `(π̃_1 ⊗ ⋯ ⊗ π̃_k)_ω̃ ↦ (π̃_1 × ⋯ × π̃_k)_ω̃`. The statement expresses the conjugacy of
two such tensor products through their data, for the following reasons.

- The centre of `G̃_r` acts on `(π̃_1 ⊗ ⋯ ⊗ π̃_k)_ω̃` through `ω̃`, and conjugation fixes the
  centre, so conjugate tensor products have the same `ω̃`.
- Two standard Levi subgroups of `GL_r(F)` are conjugate exactly when one block shape is a
  permutation of the other, and then a permutation matrix conjugates them. Conjugation by a lift
  of that matrix carries the copy of `G̃_{r_i}` in block `i` to the copy in the permuted block
  (Kaplan, Lapid and Zou, (4.3a), identify the block covers with `G̃_{r_i}`). It induces an
  automorphism of `G̃_{r_i}` over `GL_{r_i}(F)`, which multiplies by a continuous homomorphism
  `GL_{r_i}(F) → μ_n(F)`, that is, by `χ ∘ det` with `χⁿ = 1`. So the conjugate of a tensor
  product is the tensor product of the permuted factors, each changed by such a twist.
- For a fixed compatible `ω̃`, two metaplectic tensor products on the same covered Levi
  subgroup are isomorphic if and only if their factors are, block by block, isomorphic up to
  twists by characters of `G̃_{r_i}/G̃^{(n)}_{r_i}` (Zou, Theorem 2.1, part 4, from Kaplan, Lapid
  and Zou, Proposition 3.10 and §4.2). Those twists are the twists by `χ ∘ det` with `χⁿ = 1`,
  so this is weak equivalence.

Hence two tensor products with square-integrable factors are conjugate exactly when their
characters agree and their factors match, and clause 3 says that the products are isomorphic
exactly when the tensor products are conjugate.

## The proof in the source

Zou's proof does not use the metaplectic correspondence: Proposition 3.16 writes each `π̃_i` as `L(ρ̃_i, [(1−m_i)/2, (m_i−1)/2])`
for a unitary cuspidal `ρ̃_i`, Lemma 3.18 (from Kaplan, Lapid and Zou, Theorem 7.5) gives the
irreducibility of the product, and Lemma 3.19 (Waldspurger, Proposition III.4.1, whose argument
Zou notes works for finite central extensions) gives the converse. No condition such as
`gcd(n, r) = 1` enters.

## What the statement does not include

- The existence of products: for irreducible factors and a genuine character `ω` compatible with
  them, `IsKPInducedProduct.exists_of_blockScalar` gives a product, with the compatibility
  expressed through the scalar values `kpBlockScalar`.
- Essentially tempered representations; Zou treats them in Proposition 3.20 through the
  metaplectic correspondence (`KPTemperedCorrespondenceStatement` for `β = (r)`).
- The route of Flicker and Kazhdan, who noted the proposition first (*Metaplectic
  correspondence*, §27, printed p. 98, cited by Zou on "Page 18 of 33"); their proof uses the
  metaplectic correspondence.

## Sources and provenance

- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`:
  - §2.1, "Page 4 of 33": characteristic zero from §3 on; the sets `Temp(G)` and `Sqrt(G)`.
  - §2.2, "Page 5 of 33": the subgroups `H^{(n)} = {h ∈ H | det(h) ∈ F^{×n}}`.
  - §2.3, "Page 7 of 33": Theorem 2.1, the compatibility condition (2.5) and the metaplectic
    tensor product, with part 4 on isomorphisms of tensor products.
  - §3.5, "Page 18 of 33" and "Page 19 of 33": Proposition 3.17 and its proof, Lemmas 3.18
    and 3.19.
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
  (2023), doi:10.1090/ert/659: (4.3a), Definition 4.2, Remark 4.4, (4.8) and §5.2 (printed
  pp. 1064–1069); Theorem 7.5.
- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
  53–110. Source `flicker-kazhdan-1986-metaplectic-correspondence`. §27, "Tempered", Lemma and
  Proposition, printed p. 98.
