# Kottwitz's trace identity without purity from three named inputs

> **Historical CM chart.** The comparison in `CMHarrisKottwitzPowerTraceIdentityStatement` needs both the inverse-opposite frame action and the change of CM base. For the normalized tower at `vθ`, use the right-frame polynomial indexed by `θ.comp (starRingEnd ℂ)`. The earlier frame-only correction leaves the place to be transported. The conditional reductions retain their stated hypotheses. See [CM place and frame conventions](../../../notes/harris/cm-frame-frobenius-conventions.md).

> **Superseded.** `CMHarrisKottwitzPowerTraceIdentityStatement` takes the ordinary Kottwitz polynomial `IsKottwitzPolynomial` at the chart places. The ordinary action on the Harris cohomology tower uses `g ↦ op(g⁻¹)` on right frame transporters, and for this action Kottwitz's polynomial is `IsKottwitzFramePolynomial` ([KottwitzFramePolynomial](../Unitary/KottwitzFramePolynomial.md)). The earlier frame-only revision pointed to the right-frame form of this input, which takes `IsKottwitzFramePolynomial` at the chart places and serves `RightFrame.CMHarrisKottwitzTraceIdentityStatement` ([RightFrame/HarrisTaylorCMKottwitzRegularStatement](RightFrame/HarrisTaylorCMKottwitzRegularStatement.md)); this file does not contain it. This statement is kept as published, is not proved, and is not a step of the route to Harris's Theorem 1.2; `cmHarrisKottwitzTraceIdentity_of_inputs` below relates old-frame statements. The notice does not concern `CMHarrisKottwitzGoodReductionUnramifiedStatement`, `CMHarrisKottwitzCohomologyDegreeBoundStatement`, `CMHarrisKottwitzAtPlaceTrace`, `cmHarrisKottwitz_traceIdentity_atPlace` and `subsingleton_cmHarrisHeckeMultiplicity_of_level`, which involve no Kottwitz polynomial.

The declarations are in `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. This module
states three propositions about the Harris CM tower at a fixed small level `U`:

- `CMHarrisKottwitzGoodReductionUnramifiedStatement`;
- `CMHarrisKottwitzCohomologyDegreeBoundStatement`;
- `CMHarrisKottwitzPowerTraceIdentityStatement`.

The theorem `cmHarrisKottwitzTraceIdentity_of_inputs` derives the statement
`CMHarrisKottwitzTraceIdentityStatement` of the module
`HarrisTaylorCMKottwitzRegularStatement` from these three propositions. This is
Kottwitz's (5.1)–(5.6) without the weight condition. The module does not prove the
three propositions, so it does not prove `CMHarrisKottwitzTraceIdentityStatement`
outright. The parameter telescope (the data `D`, `C`, the geometric premises from
`preservation` to `htor`, the representability `q`, the coefficient field `K`, the representation `ρ`,
`existence`, `geometry`, `hRigid` and the small level `U`) and both derived-category
universes `wS` and `wR` are those of `HarrisTaylorCMKottwitzRegularStatement`,
verbatim.

Unlike the published `CMHarrisKottwitzPowerTraceInputs` (module
`HarrisTaylorCMKottwitzTraceAssembly`), nothing here asserts a weight. The three
inputs split along the separate sources of Kottwitz's §5: the geometry of the good
reduction model, the range of étale cohomological degrees, and the trace formula
computation.

## The geometric inputs

`CMHarrisKottwitzGoodReductionUnramifiedStatement` assumes the target's division and
reflex hypotheses (`∀ a : A, a ≠ 0 → IsUnit a`, and `3 ≤ n` or a second chart index).
It asserts a finite set `S₀` of finite places of `ℚ` such that, for every place
`p ∉ S₀`, every place `v` of `F` above `p`, every coefficient place `ℓ ≠ p` of `ℚ`
(with any derived-category instances at universes `wS`, `wR`), every place `λ` of `K`
above `ℓ` and every degree `i`, `CMHarrisLambdaCohomologyUnramifiedAt` holds at `v`:
the inertia group at `v` acts trivially on `H^i(S_U ×_F F̄, W)_λ`. The set `S₀` does not
depend on `ℓ`, `λ` or `i`. Kottwitz (1992), §5, first paragraph (printed p. 661), takes
`p` and `v` as in §1 and `λ` above a prime other than `p`. He says that `S_K` extends
to a smooth projective scheme over the localization of `O_E` at `v`, and the
coefficient sheaf to a smooth sheaf on it, citing *Points on some Shimura varieties
over finite fields* (§§5–6 define the moduli problem, its level coverings and its
`ℓ`-adic sheaves). Kottwitz states unramifiedness together with the weight `i + w`, as a
consequence of Deligne's purity theorem. Unramifiedness alone follows from the model
by smooth and proper base change (Milne, *Étale cohomology*, VI, Corollary 4.2,
printed p. 230). The weight is not part of this proposition.

`CMHarrisKottwitzCohomologyDegreeBoundStatement` assumes the same two hypotheses. For
every coefficient place `ℓ`, every place `λ` above it and every degree
`i > 2(n - 1)`, the `λ`-adic cohomology `cmHarrisLambdaCohomology` at level `U` in
degree `i` is a subsingleton. Here `n - 1` is the dimension of `S_U`, and the
`λ`-adic cohomology is `K_λ ⊗` the limit of the `ℓ`-power torsion cohomology groups.
For each torsion stage the vanishing is the bound `cd_ℓ ≤ 2 dim` for schemes of finite
type over a separably closed field (Milne, *Étale cohomology*, VI, Theorem 1.1,
printed p. 221). Kottwitz uses the range `0 ≤ i ≤ 2 dim S_K` in the virtual
representations of §5 (p. 661) and in (6.1) (p. 664).

## Power traces at a place

`CMHarrisKottwitzAtPlaceTrace … ℓ lam πf v a P` fixes a coefficient place `ℓ`, a place
`lam` of `K` above it, `π_f`, a finite place `v` of `F`, an integer `a` and
`P ∈ K[X]`. It asserts the existence of:

- a field embedding `j : K_λ →+* ℂ`;
- for every degree `i ≤ 2(n - 1)`, a finite-dimensional `K_λ`-space `M i` with a
  linear automorphism `T i`;
- an eventual trace identity: for every `k` at least some `N`,
  `Σ_i (−1)^i j(tr(T_i^k)) = a · Σ_{roots z of P at j|_K} z^k`
  (`complexPowerTrace` and `rootPowerSum`);
- for every degree `i`, given `CMHarrisLambdaTowerFixedVectorComparison` in degree
  `i`: a `K_λ`-linear isomorphism from `M i` to the Hecke multiplicity space
  `cmHarrisLambdaTowerHeckeMultiplicity` in degree `i`. It carries `T i` to the
  chosen geometric Frobenius `DecompositionGroupAction.geometricFrobenius` at `v`,
  taken along `chosenClosureEmbedding`.

This is Kottwitz's (5.5), `tr(Φ_v^j; W(π_f)_λ) = a(π_f) tr(Φ_v^j; V(π_p, E_v))` for all
large `j`. Here `W(π_f)_λ` is the alternating sum of the `W^i(π_f)_λ`, and
`tr(Φ_v^j; V(π_p, E_v))` is the `j`-th power sum of the roots of
`P(π_p, E_v)`. The definition asks for no weight and no unramifiedness. The automorphisms
are supplied before the fixed-vector comparison is assumed, exactly as the target's
polynomial family `H` is.

`cmHarrisKottwitz_traceIdentity_atPlace` assumes `P` monic with `P(0) ≠ 0`,
unramifiedness of the level cohomology at `v` in every degree `i ≤ 2(n − 1)`, and the
power-trace input. It concludes `CMHarrisKottwitzFrobeniusComparison` at `v` with
`H i = charpoly (T i)` and `CMHarrisKottwitzTraceIdentity (n − 1) a` at
`j ∘ (K → K_λ)`. For the comparison, finite-dimensionality of the multiplicity
space follows from the isomorphism, and the characteristic polynomials agree by
`FrobeniusPolynomial.charpoly_eq_of_comp_eq`. For the identity, the private lemma
`charpoly_traceIdentity_of_powerTrace` gets monicity from `LinearMap.charpoly_monic`
and nonzero constant terms from invertibility (`charpoly_eval_zero_ne_zero_of_isUnit`).
It converts operator traces to root power sums by `complexPowerTrace_eq_rootPowerSum`
and concludes with `alternatingPolynomial_eq_zpow_of_eventual_powerSums`. This
is the passage from (5.5) to (5.6).

`subsingleton_cmHarrisHeckeMultiplicity_of_level` takes the fixed-vector comparison in
degree `i` and the vanishing of the level-`U` cohomology in degree `i`, and concludes
that the Hecke multiplicity space in degree `i` is a subsingleton. The isomorphism
`cmHarrisLambdaTowerExtendScalarsFixedVectorsIso` identifies the `U`-fixed vectors of
the tower in degree `i` with the base change of the level cohomology. That base
change vanishes, so every map into the fixed vectors is zero.

## The trace input

`CMHarrisKottwitzPowerTraceIdentityStatement` has the binders of the target:
division, reflex, irreducibility of `ρ` over `K̄`, `π_f`, admissibility and
irreducibility over `K̄`. It asks for one integer `a` and one finite set `S` of
primes such that:

- (auxiliary places) for every `ℓ`, both derived-category instance families and every
  `λ` above `ℓ`, and for every finite set `T` of finite places of `ℚ`, there are a
  place `p ∉ T` with `ℓ ≠ p`, a place `v` of `F` above `p` and a monic `P` of
  positive degree with `P(0) ≠ 0` satisfying `CMHarrisKottwitzAtPlaceTrace` at `v`
  with `a`;
- (chart places) at every prime `p₀ ∉ S` satisfying the target's hypotheses
  (`F` unramified at `p₀`, an unramified chart `c` whose level is the `p₀`-component
  of `U`, and a decomposition `π_f ≅ π_{p₀} ⊗ π^{p₀}`), three clauses hold:
  - if `a ≠ 0` then `π_{p₀}` is spherical (`c.IsSphericalIrreducible`);
  - for every `θ`, `√p₀` and `P` with `IsKottwitzPolynomial` (the ordinary
    polynomial at `v = vθ`; see the notice above) and every coefficient place `ℓ ≠ p₀`, the identity
    `CMHarrisKottwitzAtPlaceTrace` holds at `vθ` with `a` and `P`;
  - if `π_{p₀}` is not spherical, the same holds with `P = 1`: the alternating
    power traces vanish eventually.

The second and third clauses are Kottwitz's (5.5) and the sentence before it: the
trace is `0` unless `π_p` is unramified (p. 663). The first is the second statement
of §6 (p. 664). Kottwitz derives it from "`a(π_f) ≠ 0` if and only if some
`W^i(π_f) ≠ 0`", whose proof uses purity. The proposition keeps it as a separate
clause; it is not derived from the other two. A derivation without purity would run
as follows. Let `a ≠ 0` and apply the auxiliary clause at some `λ`, giving a place `v`,
models `M i` with automorphisms `T i`, and a monic `P` of positive degree with
`P(0) ≠ 0`. If every `M i` were zero, the eventual power-trace equation would give
`a · Σ_z z^k = 0` for all large `k`, the sum running over the roots `z` of `P` with
multiplicity. As `a ≠ 0`, the root power sums would vanish for all large `k`. This is
impossible: the roots are nonzero because `P(0) ≠ 0`, and after grouping equal roots a
Vandermonde system in finitely many consecutive exponents forces each positive
multiplicity to vanish. So some `M i` is nonzero. The power-trace clause identifies
`M i` with the Hecke multiplicity space `W^i = Hom_{H(K_U)}(τ^{K_U}, X^{K_U})` only
under the fixed-vector comparison `CMHarrisLambdaTowerFixedVectorComparison` in degree
`i`. The clause does not supply that comparison, so such a derivation must assume or
prove it. Under it, `W^i ≠ 0`, so `τ^{K_U} ≠ 0`; since taking fixed vectors commutes
with extension of scalars, `π_f` has nonzero `U`-fixed vectors. Through
`π_f ≅ π_{p₀} ⊗ π^{p₀}` and the product decomposition of `U`, this gives a nonzero vector
of `π_{p₀}` fixed by the hyperspecial chart level. The other two parts of
`c.IsSphericalIrreducible` are the unramifiedness of `F` at `p₀`, which is a
hypothesis, and the irreducibility of `π_{p₀}` over `K̄`. The latter follows from the
irreducibility of `π_f` over `K̄` and the tensor factorization.

The auxiliary clause quantifies over every finite set `T` so that the auxiliary place
can be chosen outside the bad places of `CMHarrisKottwitzGoodReductionUnramifiedStatement`.
Kottwitz's argument gives (5.5) at every place above all but finitely many primes, so
the auxiliary place can be taken outside any finite set.

## The reduction

`cmHarrisKottwitzTraceIdentity_of_inputs` proves
`CMHarrisKottwitzTraceIdentityStatement.{wS, wR}` from the three propositions. It
takes `a` from the trace input and enlarges `S` by the primes under `S₀`, obtained
through `Rat.HeightOneSpectrum.primesEquiv`. The private lemma
`primesEquiv_rationalPrimePlace` shows that the prime of `rationalPrimePlace p₀` is
`p₀`, so a prime outside the enlarged set has its place outside `S₀`.

- Auxiliary clause: the trace input is applied with `T = S₀`. The resulting place
  `p ∉ S₀` gives unramifiedness in every degree, and
  `cmHarrisKottwitz_traceIdentity_atPlace` gives the comparison and the identity.
- Vanishing above `2(n − 1)`: from the degree bound by
  `subsingleton_cmHarrisHeckeMultiplicity_of_level`.
- Chart clauses: sphericity is taken over. For a Kottwitz polynomial, `P` is monic by
  `IsKottwitzPolynomial.monic_and_natDegree`. `P(0) ≠ 0` is proved: the image of `P`
  in `K̄[X]` is the characteristic polynomial of the matrix of an automorphism (the
  private lemma `kottwitzCharpoly_eval_zero_ne_zero'`), and nonvanishing descends along
  `K → K̄`. Unramifiedness at `vθ` comes from `S₀`, and
  `cmHarrisKottwitz_traceIdentity_atPlace` concludes. The non-spherical clause is the
  same with `P = 1`.

The private lemmas `matrix_charpoly_eval_zero_ne_zero'`,
`isUnit_toMatrix_linearEquiv'` and `kottwitzCharpoly_eval_zero_ne_zero'` repeat private
lemmas of `HarrisTaylorCMKottwitzTraceAssembly`, and
`charpoly_traceIdentity_of_powerTrace` is the weight-free form of its
`charpoly_virtualIdentity_of_powerTrace`; private declarations of another module are
not accessible.

## What the inputs require

- Good reduction: smooth projective integral models of the Harris tower at the good
  places, with the identification of their generic fibres with the tower. The
  Library's interface `CMHarrisTameIntegralTower` packages this scheme-level data: a
  natural isomorphism of the generic fibre with `cmHarrisTameOverTower`, relative
  smooth dimension `n − 1`, projectivity, and finite étale tame transitions.
  Smooth and proper base change also needs compatible locally constant extensions of
  the coefficient torsion sheaves `ℒ_r` to these models (Kottwitz, *Points on some
  Shimura varieties over finite fields*, §6). That interface does not contain them.
  With them, Milne VI, Corollary 4.2 gives unramifiedness of each torsion stage. The
  theorem `cmHarrisLambdaCohomologyUnramifiedAt_of_stages`
  (`HarrisTaylorCMLambdaCohomology`) passes from unramifiedness of all torsion stages
  to unramifiedness of the `λ`-adic cohomology.
- Degree bound: the cohomological dimension bound for the torsion stages, passed to
  the limit and to `K_λ`.
- Trace input: the Lefschetz–Kottwitz point count (5.1), the stable trace formula
  and the base-change fundamental lemma ((5.2)–(5.3)), pseudo-coefficients at
  infinity and Lemma 4.2 (p. 660) for (5.4)–(5.5), and the normalization identifying
  `P(π_p, E_v)` with `IsKottwitzPolynomial` (for the action of the tower, Kottwitz's
  polynomial is `IsKottwitzFramePolynomial`; see the notice above).

## Sources

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665, registered
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`: §5, printed
pp. 661–663 (first paragraph, (5.1)–(5.6)); §6, p. 664 ((6.1) and the second
paragraph).

R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. 5 (1992), 373–444, registered `kottwitz-1992-points-shimura-finite-fields`,
SHA-256 `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`: §§5–6,
printed pp. 389–393.

J. S. Milne, *Étale cohomology*, Princeton University Press (1980), registered
`milne-1980-etale-cohomology`, SHA-256
`0a2f02682f82db8385e4dc6c77c7113900b11d6c313f34f8b354a3a9a391d232`: VI, Theorem 1.1
(printed p. 221) and Corollary 4.2 (printed p. 230).

The three propositions transcribe these sources onto the Library's objects. The
reduction is an internal derivation and adds no mathematical claim beyond them.
