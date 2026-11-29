# Temperedness of a generic σ-stable representation with no proper stable induction

The module `Langlands.BaseChange.GenericSigmaNoninducedTemperedProof` proves
`Langlands.BaseChange.GenericSigmaNoninducedTemperedStatement` (module
`Langlands.BaseChange.GenericSigmaNoninducedTemperedStatement`) as the theorem
`Langlands.BaseChange.genericSigmaNoninducedTempered`, at its three universe parameters
`u`, `v` and `uW`, with no added hypothesis. In words: for a cyclic extension `E/F` of
nonarchimedean local fields of characteristic zero with generator `σ`, a generic admissible
σ-stable representation `τ` of `GL_{r+1}(E)` with unitary central character that is not
isomorphic to the smooth induction, from a proper standard block parabolic, of a smooth
σ-stable representation of its Levi product on a space in the universe of `τ`, is tempered.

The proof uses the helper modules `Langlands.BaseChange.TwistedCharacter.StableStandardInduction`
and `Langlands.BaseChange.TwistedCharacter.SingleBlockTempered`.

## Proof

1. **The p-adic presentation of `E`.** `E` is a finite extension of `F`, hence of
   characteristic zero and a nonarchimedean local field for its module topology
   (`LocalField.FiniteExtension.isLocalField_of_isModuleTopology`).
   `CharZeroLocalField.padicField E` presents it as a `PadicField`, and
   `CharZeroLocalField.topologicalData E` records its given topology, so the Library's
   classification of representations of `GL_{r+1}` over p-adic fields applies to `τ` with the
   topology of the statement.
2. **Generic classification.** The carrier of `τ` is lifted to the universe of the
   classification (`SmoothRep.universeLift`), which preserves genericity. Generic segment
   exhaustion (`Classification.genericSegmentProductExhaustion`, Zelevinsky 1980,
   Theorem 9.7(b)) identifies the lift `π` with the full normalized product of the special
   heads of a pairwise unlinked multisegment. Unlinked segments do not precede each other, so
   the multisegment is precedence ordered, and
   `Classification.orderedSegmentSquareIntegrableConversion` rewrites the product as one of
   essentially square-integrable blocks with nonincreasing exponents.
   `Classification.squareIntegrableEqualExponentGrouping` groups consecutive blocks of equal
   exponent into tempered blocks. The result is a tempered Langlands datum `d`, with strictly
   decreasing exponents, and an isomorphism of `τ` with its standard module
   `d.standardModule`.
3. **One block.** The block sizes of `d` sum to `r + 1 > 0`, so `d` has at least one block.
   Suppose it had two or more. Since `π` is irreducible, its isomorphism with the standard
   module makes it a Langlands head of `d` (`isIrreducibleHead_self`). The σ-stability of `τ`
   transfers to `π`, so `isSigmaStable_blocks_of_langlandsHead` makes every tempered block σ-stable,
   and the σ-invariant determinant power characters keep the twisted blocks σ-stable
   (`determinantPowerCharacter_entrywiseAut`). Then
   `exists_small_stable_levi_of_normalizedProductEquiv` writes `τ` as the unnormalized smooth
   induction, from the standard parabolic of the block shape of `d`, of a smooth σ-stable
   representation of the Levi product on a space in `Type uW`. This contradicts the
   non-induction hypothesis, so `d` has exactly one block.
4. **Temperedness.** `singleBlockStandard_isEssentiallyTempered` makes the one-block standard
   module, hence `τ`, essentially tempered. The space of `τ` has a nonzero vector
   (`FiniteIndexRestriction.exists_ne_zero`, by irreducibility), so
   `isTempered_of_essentiallyTempered_of_unitaryCentralCharacter` and the unitary central
   character give temperedness for the topology of `T`, which is `IsTemperedRep τ`
   (`isTemperedRep_iff_isTempered`).

The sources exclude the alternative "τ is a σ-stable proper induction" by the vanishing of
the twisted character on the σ-elliptic set; here the non-induction hypothesis of the statement
excludes it, and no twisted character enters the proof.

## Sources

- G. Henniart, B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. SMF 124 (2011), source ID
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61` (SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`): II.5.8, Lemme and its
  proof (printed p. 106). Their proof takes a Langlands triple `(α′, Ξ′, ψ′)` with
  `Π ≅ ι_{α′}(Ξ′_{ψ′})`, uses the uniqueness of Langlands data to deduce that `Ξ′` is
  σ-stable, and concludes `α′ = (n)`, so that `Π` is essentially tempered. Steps 2–3 above
  carry out this recovery of stable inducing data and the reduction to one block, using the
  Library's tempered Langlands data. Two neighbouring results of the same memoir are related
  but are not used. II.5.15, Proposition 1 (printed p. 117) states that a generic
  σ-stable irreducible representation is σ-elliptic if and only if it is essentially
  σ-discrete. II.4.7 (printed p. 89) is the unitary twist criterion: an essentially
  σ-discrete representation `ω_E Π′`, with `Π′` a σ-discrete series, is a σ-discrete series
  exactly when the character `ω` of `F^×` is unitary (here `ω_E = ω ∘ N_{E/F}`).
- J. Arthur, L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Ann. of Math. Stud. 120 (1989), source ID `arthur-clozel-1989-base-change` (SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`): Chapter 1, Lemma 2.11
  and its proof (printed pp. 18–19). The lemma assumes that the twisted character `Θ_{Π,σ}`
  does not vanish identically on the σ-elliptic set. It concludes that `Π` is σ-discrete up to
  a twist by a character. The proof recovers σ-stable inducing data by the uniqueness of the
  Langlands classification and then argues by the vanishing of twisted characters of proper
  σ-stable inductions on the σ-elliptic set ("Therefore M = G, and Π is essentially
  tempered"). Steps 2–3 above follow this route up to essential temperedness, with the
  non-induction hypothesis in place of the character hypothesis.
- The final passage from essential temperedness to temperedness (step 4) is the implemented
  argument from the unitary central character that the Library statement assumes separately.
  At the scalar matrix of a uniformizer the normalized determinant twist `|det|^{-s}` has
  absolute value `|ϖ|^{n · (-s)}`. The unitary central characters of `τ` and of its tempered
  twist force this to be `1`, hence `s = 0`. Neither source states this step in this form.
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II. On irreducible
  representations of GL(n)*, Ann. Sci. ÉNS 13 (1980), source ID `zelevinsky-1980-induced-ii`
  (SHA-256 `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`): Theorem 9.7(b)
  (printed p. 199), through `Classification.genericSegmentProductExhaustion`.
