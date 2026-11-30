# Rigidity of characters on the regular elliptic set

`Langlands.BaseChange.ellipticTraceRigidity` proves
`EllipticTraceRigidityStatement.{u, uV, uW}`. Let `F` be a characteristic-zero
nonarchimedean local field and `H` an open subgroup of finite index in `Fˣ`.
If the trace of an irreducible admissible representation `π` of `GL_n(F)` is
a nonzero scalar multiple `c` of the trace of an irreducible supercuspidal
representation `π₀` on all regular elliptic tests with determinants in `H`,
then `π ≅ π₀ ⊗ (χ ∘ det)` for a character `χ : Fˣ →* ℂˣ` trivial on `H`.
The statement allows any Haar measure and independent universes for the field
and the two representation carriers. [Exact statement](EllipticTraceRigidityStatement.md).

## Lean proof

1. `twistedCharacterLocalIntegrability` supplies a locally integrable function
   representing the twisted trace of each irreducible admissible representation,
   with local constancy near the `σ`-regular elements. The theorem formalizes
   Clozel's 1987 theorem, also used by Arthur–Clozel in Chapter 1, Proposition 2.2.
   [Twisted local integrability](TwistedCharacterLocalIntegrabilityProof.md),
   [Clozel, §3.3, Theorem 1](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/characters-of-nonconnected-reductive-pabic-groups/6F1FED6E3EBBA39FDE02718A140269B9).
2. `characterLocalIntegrability_of_twisted` takes the degree-one cyclic algebra
   `E = F`, the identity automorphism and the identity intertwiner. The twisted
   trace then equals the ordinary trace, and the cyclic norm is the identity, so
   regular semisimple points are `σ`-regular. This gives ordinary character local
   integrability and local constancy on the regular semisimple set.
   [Degree-one reduction](SigmaLiftCharacterIdentity/Reduction.md),
   [Harish-Chandra 1999, Theorem 16.3](https://doi.org/10.1090/ulect/016).
3. `ellipticTraceDeterminationFromLocalIntegrability` uses compact open tests
   and local constancy to show that the character function of a finite trace
   combination vanishes on the regular elliptic set when the combination vanishes
   on every test supported there. The ordinary Weyl decomposition expresses its
   trace on a test as a sum of integrals of character values times orbital
   integrals. If the test has vanishing orbital integrals at regular semisimple
   points outside the elliptic set, one factor vanishes at every regular point.
   [Trace determination reduction](EllipticTraceDeterminationReduction.md),
   [Henniart–Lemaire 2011, II.2.10 (2)](https://www.numdam.org/item/10.24033/msmf.436.pdf).
4. `ellipticTraceRigidityFromDetermination` applies that result to the trace
   identity averaged over the characters of `Fˣ/H`. Character orthogonality
   restricts the averaged tests to determinants in `H`, so the averaged trace
   relation holds on all regular elliptic tests. Central translation and linear
   independence of central characters isolate the terms with the central
   character of `π₀`. Trace determination extends this relation to the test
   supplied by `supercuspidalEllipticPseudoCoefficient`, whose orbital integrals
   vanish off the elliptic set at regular semisimple points. Its trace on each
   retained irreducible admissible term is one if the term is equivalent to `π₀`
   and zero otherwise. The resulting equality of counts has a nonzero
   right-hand side because `c ≠ 0` and the trivial quotient character contributes
   on the `π₀` side. Thus some quotient character twists `π` into `π₀`. Its
   inverse pulled back to `Fˣ` is the required `χ`.
   [Rigidity reduction](EllipticTraceRigidityReduction.md),
   [Supercuspidal pseudo-coefficient](SupercuspidalEllipticPseudoCoefficient.md),
   [Henniart–Lemaire 2011, II.4.8 (1)–(4)](https://www.numdam.org/item/10.24033/msmf.436.pdf),
   [Arthur–Clozel 1989, Chapter 1, Corollary 2.10 and Lemma 2.12](https://www.math.toronto.edu/arthur/pdf/30.pdf).

The reduction handles `n = 0` using the equivalence of irreducible representations
of the trivial group and the trivial character of `Fˣ`. For positive rank the
finite family of twists is indexed in universe `u`, and each carrier is lifted
to `Type (max uV uW)` with an equivalence preserving its traces. The proof
therefore instantiates trace determination at `{u, u, max uV uW}` and concludes
rigidity at `{u, uV, uW}`.
