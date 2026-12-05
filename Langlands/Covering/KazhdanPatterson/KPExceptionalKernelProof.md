# Kazhdan–Patterson, Theorem I.2.9(c), (d)

Write `V(R)` for the genuine normalized principal series
`(R.principalSeries hn).obj` of a Kazhdan–Patterson cover of `GL_{s+1}`. An
intertwiner `V(R) → V(R')` is a `KPPrincipalSeriesIntertwiner hn R R'`. Let
`P` be an exceptional inducing datum (`IsKPExceptionalCharacter`), `g₀` a lift
of the order reversal `w₀ = Fin.revPerm`, and `Q = P.weylTwist h₀`. Let
`I₀ : V(P) → V(Q)` realize the standard longest-element integral
(`HasKPIntertwiningIntegral`). For each simple reflection `s_i = simpleSwap i`
with lift `g i`:

- `Jout i : V(Q) → V(Q^{s_i})` is the pole-cleared standard operator at `Q`
  (`IsKPRegularizedIntertwinerAt`);
- `Jin i : V(P^{s_i}) → V((P^{s_i})^{s_i})` is the pole-cleared standard
  operator at `P^{s_i}` for the inverse lift. `Jin' i : V(P^{s_i}) → V(P)` is
  `Jin i` transported along `KPPrincipalSeriesCharacter.weylTwist_simple_inverse`.

Theorem I.2.9(c) and (d) say that `range I₀ = ⨅ i, ker (Jout i)` and
`ker I₀ = ⨆ i, range (Jin' i)`.

## Contents

### Simple descents and ascents

- `exists_simpleSwap_descent`: a permutation `w ≠ 1` of `Fin (s + 1)` has a
  simple reflection with `ℓ(w s_i) + 1 = ℓ(w)`, where `ℓ` is
  `permutationInversionCount`.
- `exists_simpleSwap_ascent`: a permutation `w ≠ w₀` has a simple reflection
  with `ℓ(w s_i) = ℓ(w) + 1`.
- `permutationInversionCount_simpleSwap`: `ℓ(s_i) = 1`.

The descent comes from a position `i` with `w (i + 1) < w i`, which exists
because a permutation that is monotone on adjacent positions is the identity.
The ascent applies the same argument to `w w₀`. Both then use
`permutationInversionCount_mul_simpleReflection`.

### Vanishing on an image with a single Jacquet exponent

- `comp_eq_zero_of_kpNormalizedJacquet_image_iso`. Let `I : V(R₀) → V(R)`
  have image `E` whose normalized Borel Jacquet module is isomorphic to the
  torus representation of `R`. Then every intertwiner `J : V(R) → V(R')`
  with a different central character satisfies `J ∘ I = 0`.

Proof: if `J ∘ I ≠ 0`, then `J` restricted to `E` is a nonzero map
`E → V(R')`. `E` is admissible as a subrepresentation of the admissible
`V(R)`, so Lemma I.2.7 (`KPPrincipalBorelAdjunctionStatement`) turns this map
into an injective map from the torus representation of `R'` to the Jacquet
module of `E`. Compose with the isomorphism to the torus representation of `R`
and evaluate at a nonzero vector `t`. This gives a nonzero vector on which the
centre of the covered torus acts both by the central character of `R'` and by
that of `R`, so the two characters agree.

### The identities

- `kpExceptional_range_eq_iInf_ker`: part (c), from Lemma I.2.7
  (`KPPrincipalBorelAdjunctionStatement`) and Theorem I.2.9(e)
  (`KPExceptionalImageAtCover`).
- `kpExceptional_ker_eq_iSup_range`: part (d), from Lemma I.2.7 and
  Theorem I.2.6 (`KPNormalizedWeylIntertwiningAtCover`).
- `kpExceptionalKernelAtCover_of_inputs`: `KPExceptionalKernelAtCover` at a
  fixed cover, from parts (c) and (d).
- `kpExceptionalKernel_of`: `KPExceptionalKernelStatement` from
  `KPPrincipalBorelAdjunctionStatement`, `KPExceptionalImageStatement` and
  `KPNormalizedWeylIntertwiningStatement`. It specializes the image statement to
  rank `s + 1` and the Weyl statement to the given cover.
- `kpExceptionalKernel : KPExceptionalKernelStatement`, the proof of
  Theorem I.2.9(c) and (d). It applies `kpExceptionalKernel_of` to the
  Library proofs `kpPrincipalBorelAdjunction` (Lemma I.2.7),
  `kpExceptionalImage` (Theorem I.2.9(a), (b), (e)) and
  `kpNormalizedWeylIntertwining` (Theorem I.2.6).

The inverse lift `(g i)⁻¹` projects to `s_i`. The statement module proves
this privately. Part (d) takes the proof as an argument `hgi`, which by proof
irrelevance agrees with the one in the statement.

Both parts are applications of `range_eq_iInf_ker_of_kpBorelJacquet` and
`ker_eq_iSup_range_of_kpBorelJacquet` (the module
`Langlands.Covering.KazhdanPatterson.KPBorelJacquetKernelImage`). These take
Proposition I.2.1 and Lemma I.2.7 as hypotheses. Proposition I.2.1 is supplied
by `kpPrincipalBorelJacquet`. The rest of their hypotheses are supplied as
follows.

**Regularity.** The central characters of `P` and of every Weyl twist of `P`
are regular (`isKPRegular_of_isKPExceptionalCharacter`,
`isKPRegular_kpWeylTwist_of_isKPExceptionalCharacter`).
`HasKPIntertwiningIntegral.ne_zero` gives `I₀ ≠ 0`.

**Part (c).** The composites vanish, `Jout i ∘ I₀ = 0`: by
Theorem I.2.9(e), the Jacquet module of the image of `I₀` is the torus
representation of `Q`. Regularity of `Q` makes the central character of
`Q^{s_i}` different from that of `Q`. Then apply
`comp_eq_zero_of_kpNormalizedJacquet_image_iso`.

For `w ≠ 1`, choose a descent `w = w' s_i` with `ℓ(w) = ℓ(w') + 1` and a lift
`g'` of `w'`. The Laurent continuation (`kpIntertwiningRationalityAtCover`)
gives pole-cleared operators `J₁` for `(Q^{s_i}, g')` and `J₁₂` for
`(Q, g' g_i)`. Their Haar measures are normalized against the same additive
Haar measure `μF` (`exists_kpIntertwiningNormalizedHaarMeasure`). Then:

- the length-additive composition of pole-cleared operators
  (`IsKPRegularizedIntertwinerAt.comp_of_length_add`) gives
  `J₁₂ = J₁ ∘ Jout i`, with `J₁` transported along
  `KPPrincipalSeriesCharacter.weylTwist_mul`;
- `IsKPRegularizedIntertwinerAt.ne_zero` gives `J₁₂ ≠ 0`. Its regularizing
  product of reciprocal Tate factors is nonzero at every Weyl twist of an
  exceptional character
  (`kpIntertwiningRegularizingFactor_kpWeylTwist_ne_zero_of_isKPExceptionalCharacter`,
  with `ord ϖ = 1` from `ord_eq_one_of_isUniformizingElement`).

So `T = J₁` is the required intertwiner for `w`, with target `Q^{g' g_i}`.

**Part (d).** The composites vanish, `I₀ ∘ Jin' i = 0`:
`HasKPIntertwiningIntegral.comp_regularized_simple_eq_zero`, which uses
Theorem I.2.6 at `P^{s_i}` with both factors `s_i` together with the Laurent
continuation.

For `w ≠ w₀`, choose an ascent `ℓ(w s_i) = ℓ(w) + 1` and a lift `g'` of `w`.
Every positive root has a root character of norm less than one at `P`
(`norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter`), so
`kpIntertwiningConvergenceAtCover` gives the convergent standard integral
`T : V(P) → V(P^{g'})`. `HasKPIntertwiningIntegral.comp_regularized_ne_zero`
gives `T ∘ Jin' i ≠ 0`, again because the regularizing factor is nonzero.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), Theorem I.2.9 and its proof on pp. 72–73.
