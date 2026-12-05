# Temperedness from the self-pair L-polynomial of a unitary generic representation

The theorem `Langlands.RankinSelberg.localFieldUnitaryGenericSelfPairTempered`
proves `Langlands.RankinSelberg.LocalFieldUnitaryGenericSelfPairTemperedStatement.{u, uV}`.
The field and representation carrier have independent universes. For an irreducible,
admissible, unitarizable generic representation `π` of `GL_n` over a characteristic-zero
nonarchimedean local field, the theorem deduces analytic temperedness from nonvanishing of
the certified self-pair L-polynomial `P` on `‖z‖ < 1`. The variable is `z = q^{-s}`, with
`q` the residue cardinality.

## Proof

1. The genericity witness identifies the rank with `r + 1`. The realization
   `CharZeroLocalField.padicField` puts a p-adic field structure on the original carrier.
   Uniqueness of the compatible topological data reduces the proof to the canonical
   p-adic instances. The proof lifts the representation carrier to `Type (max u uV)`
   to apply `unitaryGenericExhaustion`.
2. The exhaustion gives a normalized product of blocks `δ_i |det|^{s_i}` equivalent
   to `π`. Each `δ_i` is an irreducible, unitarizable square-integrable representation.
   The Hermitian symmetry supplies, for each `i`, a matched block `j` of the same rank
   with `δ_j ≅ δ_i` and `s_j = -s_i`. The proof sorts the blocks by nonincreasing exponent.
   The reordered product has the same composition factors by `permutedProducts`, so
   irreducibility of the original product gives an equivalence with the reordered one.
   Each untwisted block is analytically tempered by square-integrability, giving
   a `TemperedTypeDatum`.
3. Gelfand–Kazhdan duality and `inverseTransposeStandardModuleEquiv` realize the smooth
   contragredient of `π` by the reversed datum with inverse-transpose block actions and
   negated exponents. The proof applies `temperedTypeLPolynomial_product` with the
   p-adic pole bound and tail divisibility. This yields the product of the certified
   block-pair denominators for a self-dual additive Haar measure. Equivalence of the
   representations and `IsPadicSymmetricLPolynomial.unique_of_measure` identify that
   product with `P` for the supplied Haar measure. The character used here is the one
   in the supplied polynomial certificate.
4. If `s_i = a < 0`, pair block `i` of the first datum with the dual of its matched
   block `j` in the second datum. The resulting block-pair denominator is that of
   `δ_i |det|^a × δ_i^∨ |det|^a`. The lemma `matchedTwist_eval_zero` uses
   `squareIntegrable_selfPair_isRoot_one` for the untwisted pair and
   `realPowerTwistLPolynomial` for the two twists. The substitutions multiply the
   argument by `q^{-a}` twice, so evaluation at `q^{2a}` gives the untwisted denominator
   at `1`, which is zero. Since `q > 1` and `a < 0`, `‖q^{2a}‖ < 1`. The product
   formula makes this a root of `P`, contradicting the nonvanishing hypothesis.
5. Every exponent is therefore nonnegative. Applying the same inequality to its
   Hermitian partner shows that every exponent is zero. The equivalence
   `twistedProductInducedZeroIso` identifies the product with the untwisted
   square-integrable block induction. `squareIntegrableBlockInduction` supplies
   analytic temperedness, which transports back to `π`.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192. Section 2.3, p. 137, gives the
  unitary-generic exhaustion with square-integrable blocks and complementary pairs.
  Source ID `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
- H. Jacquet, I. I. Piatetski-Shapiro and J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464. Sections (8.1)–(8.2), pp. 443–445, give the
  supercuspidal and square-integrable formulas underlying the root at `1`.
  Proposition (9.4), equation (3), p. 458, gives the standard-module product formula.
  Source ID `jpss-1983-rankin-selberg`, SHA-256
  `d9feed6388ca5acf02ecc6a8cce984871a7c28f062ff441e45a71fa2d8962245`.
