# Assembly of the Eisenstein constant-term cone approximation

This file states one proposition,
`EisensteinConstantTermWeakApproximationAssemblyStatement`, and proves it by the
theorem `eisensteinConstantTermWeakApproximationAssembly`. It also proves the
intermediate theorem
`StandardParabolicFamily.standardConstantTermConeApproximation_of_maximalCompact`,
which has no separate statement definition.

## Statement

`EisensteinConstantTermWeakApproximationAssemblyStatement` is the implication

\[
\text{(a)} \;\to\; \text{(b)} \;\to\; \text{(c)} \;\to\; \text{(d)} \;\to\;
\texttt{EisensteinConstantTermWeakApproximationStatement},
\]

whose four hypotheses are Library statements and are not proved here:

- (a) `IntertwiningSquareIntegrableExpansionStatement`
  (`AdelicIntertwiningSquareIntegrableExpansionStatement`): the finite expansion
  of the intertwining operators applied to a square-integrable inducing form, in
  square-integrable inducing forms of the second parabolic;
- (b) `EisensteinImaginaryContinuationStatement` (`AdelicSpectralTransformInputs`):
  finitely many square-integrable inducing forms have Eisenstein continuations
  with one common domain of holomorphy containing the imaginary parameters;
- (c) `EisensteinUniformTemperednessStatement`
  (`AdelicEisensteinUniformTemperednessStatement`): the uniform Siegel bound for
  the values of the continued Eisenstein series themselves. For the data of an
  Eisenstein series as in the conclusion below (`K` maximal compact and Iwasawa
  for `P`, `φ` square integrable, `E` meromorphic with a domain of holomorphy
  containing every imaginary parameter and equal to the Eisenstein series at
  regular parameters) and coordinates `e` with a compact set `C`, there is `m`
  such that for every Siegel algebraic setup, threshold `t` and compact `Ω` there
  is `B` with
  \(\|E(i e(x))(z b \omega)\| \le B \sqrt{\mathrm{siegelModulus}(b)}\,
  \sigma(z b \omega)^m\) for `x ∈ C`, `z` in the canonical split-centre subgroup,
  `b` in the weak simple-root chamber of threshold `t` and `ω ∈ Ω`
  (`σ = adelicLogHeight`). This is the case `u = 1` of the estimate defining the
  space of Delorme's Proposition 4.1 ((4.5), p. 17): it bounds the values only,
  not the right derivatives `R_u E` for `u ∈ U(𝔤_∞)`, and it does not include the
  equivariance under the split centre that is part of that space;
- (d) `EisensteinJointRootHyperplaneStatement`
  (`AdelicEisensteinJointRootHyperplaneStatement`), at universe level `0`: the
  root-hyperplane form of the continued Eisenstein series, jointly in the
  parameter and the group variable.

The conclusion, `EisensteinConstantTermWeakApproximationStatement`
(`AdelicEisensteinConstantTermWeakApproximationStatement`), is unchanged. Its data
and hypotheses are:

- a number field `F` and a connected reductive group `G` over `F`;
- a parabolic subgroup `p : P ⟶ G` (a closed immersion) with Levi subgroup
  `l : M ⟶ P`, geometric unipotent radical `iU : U ⟶ P`, split component
  `a : A ⟶ M` and root presentation `r`, with `A` and the torus of `r` split;
- a subgroup `K` of `G(𝔸)` that is **maximal compact**
  (`IsMaximalCompactSubgroup F G K`) and **Iwasawa for `P`**
  (`hK : IsIwasawaCompact p K`, that is `P(𝔸)K = G(𝔸)`);
- a matrix representation `rho` of `G` that is a closed embedding, smoothness
  `hsmooth` of `G` of relative dimension `d`, a differential commutator `hcalc`,
  and a square-integrable induced form `φ` on `P` for `K`;
- a function `E` of the complex parameters of `P` and of `g ∈ G(𝔸)` and a set `D`
  containing every imaginary parameter, such that `λ ↦ E(λ)(g)` is meromorphic in
  linear coordinates on `D` for every `g`, and `E(λ)` equals the Eisenstein series
  of `φ` (`hK.eisensteinSeries φ λ`) at every `R`-regular parameter, for some `R`;
- real linear coordinates `e : ℝⁿ ≃ X^*(P) ⊗ ℝ` and a compact set `C ⊆ ℝⁿ`;
- an algebraic Siegel setup `(T, i, ν, T₀, j)` such that `K` is **Iwasawa for its
  minimal standard parabolic** `Standard.parabolicHom i ν ∅`;
- a set `J` of simple roots with some simple root not in `J` (so `Q = Q_J` is a
  proper standard parabolic) such that `K` is **Iwasawa for `Q`**
  (`hKQ : IsIwasawaCompact (Standard.parabolicHom i ν J) K`);
- an aperture `δ > 0`, a threshold `t` and a compact set `Ω ⊆ G(𝔸)`.

So `K` is maximal compact and Iwasawa for three parabolics: `P`, the minimal
standard parabolic of the setup, and `Q`; maximality is a separate condition.
The conclusion is that there are `ε > 0`, `m`, `B` and finitely many
`(c_q, V_q, L_q, Φ_q)`, with `c_q : ℝⁿ → ℂ` smooth, `L_q` a surjective real linear
map from a subspace `V_q ⊆ ℝⁿ` onto `X^*(Q) ⊗ ℝ`, and `Φ_q(x, g)` continuous in
`x`, such that

- `Φ_q(x + v, g) = H_Q`-height power of `i L_q(v)` at `g` times `Φ_q(x, g)` for
  `v ∈ V_q` (`hKQ.heightPower`);
- \(\|\Phi_q(x, z b \omega)\| \le B \sqrt{\mathrm{siegelModulus}(b)}\,
  \sigma(z b \omega)^m\) for `x ∈ C`, `z` in the canonical split-centre subgroup,
  `b` in the weak simple-root chamber of threshold `t` and `ω ∈ Ω`;
- for the same `x`, `z`, `b`, `ω` and every `R` with `|log |β(b)|| ≤ R` for all
  simple roots `β` and `δ R ≤ log |α(b)|` for all simple roots `α ∉ J`, the
  constant term along the unipotent radical of `Q` satisfies
  \(\|E(i e(x))_Q(z b \omega) - \sum_q c_q(x)\,\Phi_q(x, z b \omega)\| \le
  B \sqrt{\mathrm{siegelModulus}(b)}\, e^{-\varepsilon R}\).

Here `siegelModulus(b)` is the Siegel modulus at the positive torus point `b`, a
point-dependent factor distinct from the aperture `δ`.

### The intermediate theorem

`StandardParabolicFamily.standardConstantTermConeApproximation_of_maximalCompact`
concerns a standard parabolic family `fam`, standard indices `I` (inducing) and `J`
(target) and a subgroup `K` that is Iwasawa for the parabolics of `I` and of `J`.
Its hypotheses are (a)–(d),
`AdelicAutomorphicExponentDecompositionStatement`,
`SquareIntegrableConstantTermExponentSignsStatement`, that `K` is maximal compact,
that `rho` is a closed embedding, that `φ` is a square-integrable inducing form on
the parabolic of `I` for `K`, that `E` is meromorphic in linear coordinates with a
domain of holomorphy `D` containing every imaginary parameter and equals the
Eisenstein series of `φ` at all sufficiently regular parameters, that `e` is a
real linear coordinate system on the real parameters and `C` a compact set of
coordinates, that `j : T₀ ⟶ T` belongs to a Siegel algebraic setup, that some
simple root is not in `J`, that `δ > 0`, and that `Ω` is compact; `t` is any
threshold. Its conclusion is `HasConstantTermConeApproximation`
(`AdelicConstantTermConeApproximation`) for the family
`x ↦ C_J(E(i e(x)))`, with the Iwasawa height of the parabolic of `J` for `K`. It
differs from `standardConstantTermConeApproximation`
(`AdelicStandardConstantTermConeApproximation`) in that `K` is not assumed to be
Iwasawa for the minimal parabolic nor to have maximal compact traces on the
standard Levis.

## Proof

### Standard pair, arbitrary maximal compact

1. `StandardParabolicFamily.exists_goodCompact`, applied to the proved theorem
   `bruhatTitsAvailability`, gives a maximal compact subgroup `L` that is Iwasawa
   for the minimal standard parabolic and has maximal compact trace on every
   standard Levi.
2. `infiniteAdelicMaximalCompactConjugacy` gives an archimedean point `b` that
   conjugates the archimedean part of `K` to that of `L`.
3. `constantTermCompactChangeContinuation` (this uses (b) and (d)) gives finitely
   many square-integrable inducing forms `v_i` for `L`, a continuation `EL` of
   their Eisenstein series for `L` on one domain, and smooth weights `w_i` of
   modulus one, with
   \(C_J(E(i e(x)))(g\,b) = \sum_i w_i(x)\, C_J(EL_i(i e(x)))(g)\).
4. `standardConstantTermConeApproximation` (this uses (a)–(d), the exponent
   decomposition and the exponent signs) gives, for each `i`, the cone
   approximation of `x ↦ C_J(EL_i(i e(x)))` for the height of `L` on the compact
   set `Ω s`, where `s = b⁻¹`.
5. `exists_cutoff_family` gives the finite injective family of values of the
   height difference between `L` and `K` along `s`, and
   `HasConstantTermConeApproximation.rightTranslate`
   (`AdelicConstantTermConeCompactChange`) turns the approximation of step 4 into
   one of `x ↦ (g ↦ C_J(EL_i(i e(x)))(g s))` for the height of `K` on `Ω`.
6. By step 3 at the point `g s`, the constant term of `E` is the sum over `i` of
   `w_i(x)` times these translated families.
   `HasConstantTermConeApproximation.sum` gives the approximation of the sum; it
   needs a simple root, which the properness of the target supplies.

### General presentation

Let the data of `EisensteinConstantTermWeakApproximationStatement` be given.

1. `adelicNormalizedExponentDecompositionReduction`, applied to
   `parabolicHarishChandraFiniteness_of_arithmetic_and_center`,
   `arithmeticHarishChandraFiniteness_of_leviCenterRestriction` and
   `parabolicLeviCenterRestriction`, proves
   `AdelicAutomorphicExponentDecompositionStatement`. The theorem
   `squareIntegrableConstantTermExponentSigns` proves
   `SquareIntegrableConstantTermExponentSignsStatement`.
2. The Siegel setup gives the standard parabolic family
   `StandardParabolicFamily.ofMaximalSplitTorus`; `K` is Iwasawa for its minimal
   parabolic and for the parabolic of `J`.
3. `eisensteinFixedCompactStandardization` gives a standard index `I` for which `K`
   is Iwasawa, a real linear isomorphism `eR` of the real parameters of `P` and of
   the parabolic of `I`, a square-integrable inducing form `φ'` on the parabolic of
   `I`, a continuation `E'` of its Eisenstein series, and a function `c`, smooth
   and of modulus one on the imaginary parameters, with `E λ = c(λ) • E'(eC λ)`,
   where `eC` is the complex linear isomorphism that agrees with `eR` on the
   imaginary parameters.
4. The intermediate theorem, with the coordinates `e` followed by `eR`, gives the
   cone approximation of `x ↦ C_J(E'(i eR(e x)))`.
5. The unipotent radical of the parabolic of `J` in the family has the same range
   as `Standard.unipotentHom i ν J` (`Standard.unipotentToParabolic_comp`), so the
   two constant terms agree (`subgroupConstantTerm_eq_of_range_eq`), and the
   constant term commutes with the scalar `c` (`subgroupConstantTerm_smul`). Hence
   the constant term of `E(i e(x))` along `Q` is `c(i e(x))` times the family of
   step 4.
6. `HasConstantTermConeApproximation.sum` for a one-element family, with the
   coefficient `x ↦ c(i e(x))` of modulus one, gives the approximation, which is
   the conclusion of `EisensteinConstantTermWeakApproximationStatement`.

## Sources

- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107: the relative Eisenstein series (4.1) and the weak constant term (4.3),
  §4.1, p. 16; the exponents (4.4) and Proposition 4.1, p. 17; Lemmas 5.1, 5.2 and
  5.3 with their proofs, §5.1, pp. 18–20. The conclusion formalizes the
  constant-term estimate used in the proof of Lemma 5.3: the estimate for the
  difference of the ordinary and the weak constant term in the proof of Lemma 5.1,
  carried out for Eisenstein series at imaginary parameters as in the proof of
  Lemma 5.3, with the passage to the cone of Lemma 5.2. It is not the displayed
  estimate of Lemma 5.3, which starts from `E_P` itself rather than from its
  constant term along `Q`, and it does not identify the approximating family with
  the weak constant term. Delorme fixes a standard parabolic and
  one maximal compact subgroup in good position. The two transports of this file,
  to an arbitrary maximal compact subgroup and to an arbitrary presentation of
  the inducing parabolic, are not in the source: they are derived from the
  Iwasawa twist that defines the Eisenstein series and from the fact that the
  constant term along `Q` is the same integral over the unipotent radical of `Q`
  for both presentations.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
  series*, in *On Certain L-Functions*, Clay Math. Proc. 13 (2011): (12)–(13),
  Lemma 6 and Corollary 2, pp. 321–323, for the exponents of the remainder; they
  enter through `standardConstantTermConeApproximation`.

This file proves none of the statements (a)–(d).
