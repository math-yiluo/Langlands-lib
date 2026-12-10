# DiscreteSeriesCoefficientCharacterPairingReductionStatement

Module `Langlands.Representation.RealReductive.DiscreteSeriesCoefficientCharacterPairingReductionStatement`.
It states `Langlands.RealReductive.DiscreteSeriesCoefficientCharacterPairingReductionStatement R`
and does not prove it.

## Statement

For a linear real reductive group `R` with the Borel measurable structure on
\(^{0}G\) (`R.zeroGroup`), the statement is the implication

\[
  \text{S6.7} \Longrightarrow \text{(I4)} \Longrightarrow \text{(I5)}
  \Longrightarrow \text{(I6)} \Longrightarrow \text{S13.2},
\]

whose terms are the following Library statements about `R`. Each of S6.7,
(I4), (I5) and S13.2 begins with the hypothesis `R.IsInnerType` and
quantifies over all Haar measures `μ` on \(^{0}G\); S6.7, (I4), (I5) and (I6)
also quantify over all Iwasawa coordinates `dI : R.IwasawaCoordinates`, which
fix the spherical function `Ξ = RealReductiveGroup.sphericalXi dI`. The
Cartan length is `σ = R.cartanLength`, and `ν_s(f) = sup |f| Ξ⁻¹ (1 + σ)^s`
is the order-zero seminorm on \(^{0}G\).

- S6.7, `DiscreteSeriesCoefficientDecayStatement R`: if `R` is of inner
  type, then for every `dI`, every Haar measure `μ`, every irreducible
  discrete series `π` (`IsDiscreteSeries R π μ`) on which \(A_G\) acts by
  the scalars `χ a` of a continuous character `χ`, all `K`-finite `x, y`
  and every `s ≥ 0`, the coefficient `g ↦ ⟪x, π(g) y⟫` on \(^{0}G\) has
  `ν_s < ∞`.
- (I4), `TemperedCharacterWeightIntegrableStatement R`: if `R` is of inner
  type, then for every `dI`, every Haar measure `μ`, every irreducible
  tempered `τ` (`IsTempered R τ μ`) on which \(A_G\) acts by the scalars
  `(χ a)⁻¹`, and every regular character function `Θ` of `τ`
  (`IsRegularCharacterFunction τ χ μ Θ`), there is `r ≥ 0` such that
  `Θ Ξ (1 + σ)^{-r}` is `μ`-integrable on \(^{0}G\).
- (I5), `TemperedCharacterTraceOrderZeroStatement R`: if `R` is of inner
  type, then for every `dI`, every Haar measure `μ`, and `τ`, `χ`, `Θ` as
  in (I4), and every continuous function `f` on \(^{0}G\) whose two-sided
  `K`-translates span a finite-dimensional space and with `ν_s(f) < ∞` for
  every `s ≥ 0`: the product `f Θ` is `μ`-integrable, and there are `n` and
  an orthonormal family `v : Fin n → τ.Space` of `K`-finite vectors whose
  span is `K`-stable, such that each `g ↦ f(g) ⟪vᵢ, τ(g) vᵢ⟫` is
  `μ`-integrable and
  `∫ f Θ dμ = ∑ᵢ ∫ f(g) ⟪vᵢ, τ(g) vᵢ⟫ dμ(g)`.
- (I6), `XiSquareWeightIntegrableStatement R`: for every `dI` and every
  Haar measure `μ` there is a threshold `r₀` such that
  `Ξ² (1 + σ)^{-r}` is `μ`-integrable on \(^{0}G\) for every `r ≥ r₀`.
  This statement has no inner-type hypothesis.
- S13.2, `DiscreteSeriesCoefficientCharacterPairingStatement R`: if `R` is
  of inner type, then for every Haar measure `μ`, every irreducible discrete
  series `π` on which \(A_G\) acts by the scalars `(χ a)⁻¹` and which has a
  central character `ω` (`HasCentralCharacter R (linearRepresentation
  π.action) ω`), every `x` and `d` with
  `R.IsNormalizedInverseCoefficient π μ x d` (a unit `K`-finite vector `x`
  and its formal degree `d`), the normalized inverse coefficient
  `b(g) = d ⟪x, π(g⁻¹) x⟫`, and every irreducible tempered `τ` on which
  \(A_G\) acts by the same scalars `(χ a)⁻¹`, with a regular character
  function `Θ`: the product `b Θ` is `μ`-integrable on \(^{0}G\), and
  `∫ b Θ dμ = 0` when `τ` is not a discrete series.

S6.7 and S13.2 are items of the design note
`notes/representation/real-reductive-groups-design.md`. The discrete series
`π` is taken at universe `w` and the tempered representation `τ` at
universe `w'`; S6.7 is stated at `w`, and (I4) and (I5) at `w'`, so that
each input speaks about the representations of S13.2 to which it is
applied.

## Origin

The implication is derived: it cuts the argument for S13.2 at the analytic
inputs it uses, and does not appear in this form in a source. Fix `R` of
inner type, a Haar measure `μ`, Iwasawa coordinates `dI`, and `π`, `x`, `d`,
`τ`, `Θ` as in S13.2.

- Integrability of `b Θ`. Since `π` is unitary on \(^{0}G\),
  `|b(g)| = d |⟪x, π(g) x⟫|`. The character `a ↦ χ(a)⁻¹` by which \(A_G\)
  acts on `π` is continuous, because it is read off from the continuous
  orbit map of the nonzero vector `x`. So S6.7 applies to the diagonal
  coefficient of `x` and gives `|b| ≤ C Ξ (1 + σ)^{-r}` for every `r ≥ 0`;
  (I4) gives the integrability of `Θ` against this weight for one `r`.
- Reduction to coefficient pairings. The function `b` is continuous, its
  two-sided `K`-translates span a finite-dimensional space because `x` is
  `K`-finite, and its seminorms `ν_s(b)` are finite by the bound above. So
  (I5) applies to `f = b` and gives an orthonormal family `v₁, …, vₙ` of
  `K`-finite vectors of `τ` with `∫ b Θ dμ = ∑ᵢ ∫ b(g) ⟪vᵢ, τ(g) vᵢ⟫ dμ(g)`.
  Since \(^{0}G\) is unimodular here, `μ` is invariant under inversion, and
  the unitarity of `τ` on \(^{0}G\) turns the `i`-th term into `d` times
  the pairing integral `∫ ⟪x, π(g) x⟫ ⟪τ(g) vᵢ, vᵢ⟫ dμ(g)`.
- Convergence of the coefficient pairings. The restrictions of `π` and `τ`
  to \(^{0}G\) are irreducible, because \(A_G\) acts by scalars and \(G\) is
  the product of \(^{0}G\) and \(A_G\), and unitary, since the discrete series
  and tempered predicates include unitarity on \(^{0}G\); hence they are
  admissible. `τ` itself is admissible, being irreducible with \(A_G\)
  acting by scalars, so `temperedLpXi` turns its temperedness into the
  `Ξ` form `IsTemperedXi R τ dI`: each `K`-finite coefficient of `τ` is
  bounded by a constant multiple of `Ξ`. With S6.7 for the `K`-finite
  coefficients of `π` and (I6) for `Ξ² (1 + σ)^{-r}` with `r ≥ r₀`, every
  pairing integral `∫ ⟪x, π(g) y⟫ ⟪τ(g) u, vᵢ⟫ dμ(g)`, with `y` and `u`
  `K`-finite, converges absolutely. These are the general matrix-coefficient
  pairings used in the last step; (I6) is needed only for them.
- Vanishing. If some term of the sum is nonzero, the pairing integrals with
  `y` and `u` in the Harish-Chandra modules of `π` and `τ` on \(^{0}G\)
  form a nonzero `(𝔤, K)`-invariant sesquilinear form. By the
  representability of such forms and Schur's lemma it gives an isomorphism
  of the two Harish-Chandra modules. Wallach 1988, Theorem 3.4.11,
  pp. 85–86, shows that two irreducible unitary representations are
  unitarily equivalent if and only if they are infinitesimally equivalent;
  it applies to the irreducible unitary restrictions of `π` and `τ` to
  \(^{0}G\). So `τ` is unitarily equivalent to `π` on \(^{0}G\), hence
  square integrable there, and `τ` is a discrete series. Thus `∫ b Θ dμ = 0`
  when `τ` is not a discrete series.

The sources describe these steps in their own settings. Harish-Chandra,
*Discrete series for semisimple Lie groups II* (1966), works with connected
acceptable groups (§§7 and 17). His Theorem 10, pp. 52–53, bounds the
`K`-finite coefficients of a tempered representation by
`C Ξ (1 + σ)^m` for some `m`; the reduction uses instead the bound by a
constant multiple of `Ξ`, which the Library supplies through `temperedLpXi`
for irreducible admissible representations. The proof of Theorem 10
identifies the component of the character attached to a finite set of
`K`-types with the trace of `τ(g)` compressed to the finite-dimensional sum
of these `K`-types, and the Corollary to Theorem 9, pp. 51–52, gives the
corresponding integral formula for functions in the smooth Schwartz space.
(I5) assumes that identity directly for continuous, two-sided `K`-finite
functions with finite order-zero seminorms, since S6.7 gives only order-zero
estimates. The page of `DiscreteSeriesCoefficientCharacterPairingStatement`
cites the same sources for S13.2, where the comparison of the character
pairing with the trace pairing is made by Schwartz approximation. The
statement keeps the four analytic inputs as hypotheses and asserts only the
implication.
