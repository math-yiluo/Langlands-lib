# Irreducibility of the highest general-linear derivative over local fields

`Langlands.AllFieldBZ.Derivative.generalLinearHighestDerivativeIrreducibility F T`
proves the proposition
`Langlands.AllFieldBZ.Derivative.GeneralLinearHighestDerivativeIrreducibility.{uF, uV} F T`
for every `F : LocalFieldPackage.{uF}` (a nonarchimedean local field of any
characteristic) and every topological realization `T : F.TopologicalData`, without
changing the statement or its imports. The theorem applies to every positive rank `N`,
every nontrivial continuous unitary additive character `ψ : UnitaryAdditiveCharacter
F.Carrier` for the topology of `T` (as in Bernstein–Zelevinsky 1977, §3.1, the character
defining the mirabolic derivative is nontrivial), every irreducible smooth complex `π` of
`GL_N(F)` on a carrier in universe `max uF uV`, and every order `0 < k ≤ N` at which the
derivative of `π` is nonzero while all higher feasible derivatives vanish. There is no
admissibility, finite-length or unitarity premise on `π`, and the result includes highest
derivatives of rank zero.

The target is the irreducibility assertion of A. V. Zelevinsky, *Induced representations
of reductive p-adic groups II. On irreducible representations of GL(n)*, Ann. Sci.
ENS (4) 13 (1980), Theorem 8.1, p. 195 (`zelevinsky-1980-induced-ii`). The proof does
not identify the multisegment label of the derivative, the other assertion of
Theorem 8.1.

## Implemented proof

1. **Realizing `π`.** Socle exhaustion
   (`Langlands.AllFieldBZ.Classification.multisegmentSocleExhaustion`) embeds `π` in a
   precedence-ordered product of segment socles with datum `d`. The one-step lemma
   `segmentProduct_step` and exactness of the derivatives show that `k` is the total
   cuspidal rank `k_d` of `d`. If `k < k_d`, the one-step lemma makes the order-`k_d`
   derivative of the subrepresentation `π` nonzero, against the vanishing hypothesis.
   If `k > k_d`, the order-`k` derivative of `π` embeds into a zero derivative of the
   product, against the nonvanishing hypothesis. The derivative
   `X` of `π` at order `k` embeds in the truncated product `d'`.
2. **Realizing `π' = |det| π̃`.** `π` is admissible (`CuspidalSupport.cuspidalEmbedding`),
   so its smooth contragredient is irreducible
   (`SmoothRep.isIrreducible_contragredient_iff`, compact open subgroups being cofinal by
   `compactOpen_cofinal_allFieldBZ`), and so is its twist `π'` by `|det|`
   (`ProductDualTwist.absCharacter` composed with the determinant). Socle exhaustion
   embeds `π'` in a precedence-ordered product with datum `c`.
3. **Equal level sequences.** Evaluation pairs `π` with `π̃` invariantly,
   nondegenerately in `π` by injectivity into the smooth bidual.
   `derivativeChain_of_pairing` gives `π̃` the chain along `levelSequence` of `d`, and
   determinant-twist invariance (`derivativeChain_twist_iff`) passes it to `π'`.
   Evaluation also pairs `π'` invariantly with the twist of `π` by `|det|⁻¹` (the inverse
   character), nondegenerately in `π'`. The same two lemmas give `π` the chain along
   `levelSequence` of `c`. Then `levelSequence_eq_of_chains` shows that `c` and `d` have
   the same level sequence. In particular `k` is also the total rank of `c`, the
   derivative `Y` of `π'` at order `k` embeds in the truncated product `c'`, and `c'`
   and `d'` have the same level sequence.
4. **A line.** If `N - k = 0`, the truncated product `d'` has dimension one
   (`SegmentProductOrderedAssembly.finrank_zeroDatum`), so the nonzero `X` is a line and
   is irreducible.
5. **Smooth duality of the derivatives.** Otherwise, evaluation pairs the mirabolic
   restrictions of `π` and `π'` with covariance `|det|`, nondegenerately on both sides.
   Bernstein–Zelevinsky (1977), Proposition 3.8 (`mirabolicHighestDerivativePairing`),
   applied in each direction and transported to the actual `GL` derivatives, gives an
   invariant pairing nondegenerate in `X` and an invariant pairing nondegenerate in `Y`.
   `Y` has finite length as a subrepresentation of the truncated product
   (`segmentSocleProduct_isFiniteLength`), hence is admissible since irreducible
   representations are admissible. The first pairing gives an injection `X → Ỹ`;
   smooth contragredient exactness and biduality turn it into a surjection `Y → X̃`.
   The second pairing gives an injection `Y → X̃`. The surjection bounds the length of
   `X̃` by that of `Y`, and a proper image of the injection would have strictly smaller
   length than `X̃`. Thus `Y ≅ X̃`.
6. **A quotient cannot both lose and retain the chain.** If `S` were a nonzero proper
   subrepresentation of `X`, write `W = X/S`. By `not_derivativeChain_of_quotient`, `W`
   fails the chain along `levelSequence` of `d'`. Yet `W̃` is nonzero (smooth functionals
   separate vectors), and its pullback embeds into `X̃ ≅ Y`, hence into `c'.induced`.
   Evaluation pairs `W̃` with `W` invariantly and nondegenerately in `W̃`, so
   `derivativeChain_of_pairing` gives `W` the chain along `levelSequence` of `c'`, the
   same sequence. This contradiction gives the subrepresentation dichotomy for `X`, and
   the nonvanishing hypothesis supplies its nontriviality.

Steps 4–6 follow the p-adic proof `Langlands.Derivative.generalLinearHighestDerivativeIrreducibility`.
That proof obtains step 3 from the compatibility of socle realizations with
contragredients and real twists, which identifies the multisegment of `π'`. Here step 3
compares the level sequences directly through derivative chains, without identifying
the multisegment of `π'`. The duality part follows the approach of Zelevinsky's proof.
The final contradiction instead uses iterated nonvanishing along the level sequence; it
does not use the multiplicity-one result of Theorem 7.1 or uniqueness of the highest
derivative's irreducible constituents.

The helper statements `eq_zero_of_forall_smoothDual`, `pairingHom_injective`,
`dualIso_of_pairings`, `gl_pairing_of_highest` and `nontrivial_of_irreducible` are
private to this module.
