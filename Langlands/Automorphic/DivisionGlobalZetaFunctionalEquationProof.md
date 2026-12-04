# The division-unit global functional equation

`divisionGlobalZetaFunctionalEquation` proves
`DivisionGlobalZetaFunctionalEquationStatement`. Let `F` be a number field and
`A` a nontrivial finite-dimensional central `F`-algebra in which every
nonzero element is a unit. Let `G` be its unit group scheme in the basis
`Module.finBasis F A` and let `π` be the right regular representation on
`L²` of the canonical quotient. For an irreducible subrepresentation `T`,
vectors `u, v ∈ T` and a Schwartz–Bruhat test `Φ`, the two zeta integrals of
the coefficient `f = coefficient F A hG u v` and of `g ↦ f(g⁻¹)` against
`Φ` and `fourier F A Φ` have meromorphic continuations. These continuations
are holomorphic on `Re(s) > n` and satisfy `Z(s) = Zdual(n - s)` as
meromorphic germs. Here `n` is the reduced degree. The proof only uses that
`u` and `v` lie in `L²` of the canonical quotient, so it covers every
irreducible summand and the automorphic character lines.

## Notation

Write `λ = divisionRate F A = [F:ℚ] n`, which is positive, and
`a_t = divisionRay F A t` for the central scalar point with archimedean
components `exp t`. Then `|Nrd(a_t)| = exp(λ t)`. `H` is the norm-one
subgroup with Haar measure `μ`. `D` is a `DivisionDomain`, a Borel
fundamental domain for the principal lattice in `H` with compact closure,
and `ν = D.measure`. The Mellin weight is
`mellinWeight λ s t = exp(λ s t)`, of absolute value `exp(λ Re(s) t)`.

## Absolute convergence

Let `a, b : H → ℂ` be measurable and `ν`-integrable, with `b` invariant
under the lattice.

* `lintegral_slicedZeta_exp_le` (private): if
  `divisionThetaNorm F A Φ x (y a_t) ≤ K exp(-r t)` for all `x, y ∈ D.set`,
  then the integral over `H` of the norm of
  `slicedTest F A Φ t h · slicedCoefficient F A D a b h · mellinWeight λ s t`
  is at most `K · weightMass F A D a b · exp((λ Re(s) - r) t)`. This is the
  bound of `slicedZeta_unfold` multiplied by `‖mellinWeight λ s t‖`.
* `slicedZeta_mellin_unfold` (private): let `Re(s) > n` and let `rowTest F A Φ`
  be continuous and row dominated. Choose `r₁` with `λ n < r₁ < λ Re(s)` and
  set `r₂ = λ Re(s) + 1`. `divisionDomain_thetaBound` gives constants `K₁`
  and `K₂` for these exponents. The function equal to
  `K₁ M exp((λ Re(s) - r₁) t)` for `t ≤ 0` and to
  `K₂ M exp((λ Re(s) - r₂) t)` for `t > 0`, with `M = weightMass F A D a b`,
  is Lebesgue integrable. By the previous bound it dominates the inner
  integrals. Tonelli's theorem proves that the integrand
  `(t, h) ↦ slicedTest · slicedCoefficient · mellinWeight` is integrable
  for Lebesgue measure times `μ`. Fubini's theorem and the identity of
  `slicedZeta_unfold` then show that its integral is
  `∫ weightedTheta F A D Φ a b t · mellinWeight λ s t dt`, and that this
  last integrand is integrable.

## Haar measure in logarithmic coordinates

`multiplicativeToAdd` is the identity of the underlying set as a
measurable equivalence `Multiplicative ℝ ≃ ℝ`. Here `Multiplicative ℝ`
carries the measurable structure of `ℝ`. It carries `logVolume` to
Lebesgue measure (`measurePreserving_multiplicativeToAdd`). `logCoordinate`
is its product with the identity of `H`, and
`measurePreserving_logCoordinate` shows that it carries
`divisionProductHaar F A` to Lebesgue measure times `μ`.

## The zeta integral as a Mellin integral

Let `hG` state that `G` is connected reductive, and let `c > 0` be
`divisionHaarScalar F A hdiv hG`. Let `f` be a function on the adelic points
with `f(a_t h) = slicedCoefficient F A D a b h` for all `t` and all
`h ∈ H`. `zetaIntegral_eq_weighted` (private) shows, for `Re(s) > n`:

* `zetaIntegrand F A Φ f s` is integrable for Haar measure;
* `t ↦ weightedTheta F A D Φ a b t · mellinWeight λ s t` is integrable;
* `zetaIntegral F A Φ f s = c · ∫ weightedTheta F A D Φ a b t · mellinWeight λ s t dt`.

The measure-preserving isomorphism `divisionSplit`,
`(t, h) ↦ a_t h`, carries `c · divisionProductHaar F A` to Haar measure
(`measurePreserving_divisionSplit`). The zeta integrand at `a_t h` is
`slicedTest F A Φ t h · slicedCoefficient F A D a b h · mellinWeight λ s t`.
This uses `reducedNormAbs_divisionSplit_cpow`, the hypothesis on `f` and
the centrality of `a_t`. The statement then follows from
`slicedZeta_mellin_unfold` after the change of variables by `divisionSplit`
and `logCoordinate`.

## Continuation

`isZetaContinuation_of_mellin` (private) applies to measurable functions
`W` and `V` with every positive exponential moment, constants `a` and `b`,
and the Poisson relation
`W(t) + a = exp(-λ n t) (V(-t) + b)` for all `t`. Suppose that, for
`Re(s) > n`, the zeta integral is integrable and equals
`c · ∫ W(t) mellinWeight λ s t dt` with an integrable integrand. Then
`s ↦ c · continuedMellin λ n W V a b s` is a zeta continuation
(`IsZetaContinuation`). It is meromorphic by
`meromorphic_continuedMellin` and holomorphic on `Re(s) > n` by
`analyticOnNhd_continuedMellin`. It agrees with the zeta integral there
by `continuedMellin_eq_integral`.

## The functional equation for two Hilbert vectors

`functionalEquation` (private) treats arbitrary `u, v ∈ L²` of the
canonical quotient. It takes a transversal `D` from
`nonempty_divisionDomain`, the weights `a = conj(quotientWeight F A v)` and
`b = quotientWeight F A u`, and

* `W = weightedTheta F A D Φ a b` and `V = weightedTheta F A D (fourier F A Φ) b a`;
* `a₀ = weightPeriod F A D a b · Φ(0)` and
  `b₀ = weightPeriod F A D a b · (fourier F A Φ)(0)`.

The weights are measurable, `ν`-integrable and invariant under the
lattice. `coefficient_split_integral` gives the hypothesis of
`zetaIntegral_eq_weighted` for `f`. `coefficient_inverse_split_integral`
gives it for `g ↦ f(g⁻¹)` with the two weights exchanged.
`rowTest_properties` and `rowTest_fourier_properties` give continuity and
row domination for `Φ` and `fourier F A Φ`. `weightedTheta_bound` and
`positiveExponentialMoments_of_decay` give every positive exponential
moment of `W` and `V`. `weightedTheta_poisson` is the Poisson relation for
`(W, V, a₀, b₀)`, and `swap_poissonRelation` gives the relation for
`(V, W, b₀, a₀)`. `isZetaContinuation_of_mellin` therefore produces
`Z = c · continuedMellin λ n W V a₀ b₀` and
`Zdual = c · continuedMellin λ n V W b₀ a₀`.
`continuedMellin_reflection` gives `Z(s) = Zdual(n - s)` for every `s`,
hence as meromorphic germs.

## The statement

The statement fixes `IsSimpleRing A` by a local definition and the
connected reductive structure by
`FiniteAlgebraUnits.isConnectedReductive`. The final theorem derives
`IsSimpleRing A` from the division-ring structure
`DivisionRing.ofIsUnitOrEqZero` and applies `functionalEquation` to the
vectors `u` and `v` of `T`.

Under `Nontrivial A` the instance `Module.FaithfullyFlat.instOfNontrivialOfFree`
gives a second proof of `Module.Free F A`, and hence a second elaboration of
`FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`. The two
elaborations are definitionally equal, but the group scheme is reducible,
so unifying them unfolds its construction. This module removes that
instance locally, as do the modules it imports, and keeps the instance
path of the definitions it uses. The statement itself is elaborated with
the faithfully flat instance, so the final step checks this definitional
equality once. Its heartbeat limit is raised for this reason.

## Sources

The quotient coefficient and reflected integral are those of
R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, LNM 260
(1972), (13.1)–(13.7) and Theorem 13.8, printed pp. 176–179 (PDF pp.
186–189). The retained source is `godement-jacquet-1972-zeta-simple-algebras`,
SHA-256 `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568`.
The trace duality and the division-algebra Poisson argument with the zero
terms are from A. Weil, *Basic Number Theory*, 2nd ed. (1973), Chapter XI
§§1–2 and Proposition 2, printed pp. 202–206 (PDF pp. 219–223). The retained
source is `weil-1973-basic-number-theory`, SHA-256
`32fff78f8ccc5d6378907941e26746c34e20fc3adf5096508844cfe8a301e33b`.
