# The two-place character identity from the two-place trace identity

The module `Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceTraceReduction`
proves `divisionTwoPlaceIdentity_of_traceIdentity`: the trace identity on
matching tests `DivisionTwoPlaceTraceIdentityStatement`, together with
`DivisionMatchingIntegralStatement.{0}` (equality of the Haar integrals of
matching regular-supported tests), implies
`DivisionTwoPlaceIdentityStatement` in all universes. This is the passage
from the matching-test trace identity of Deligne–Kazhdan–Vignéras (DKV),
§B.1.b (printed p. 79), to the pointwise product character equation at the
opening of DKV, §B.1.f (printed p. 81), with the square integrability of
the split factors from genericity and elliptic nonvanishing (DKV, §B.1.c,
printed p. 79), together with the reductions to fields in `Type` and to a
central character of finite order. Small matching tests near corresponding
regular elements make the passage from traces to values, as in Badulescu
2002, proof of Proposition 5.8 (printed p. 734); the module
`DivisionCoefficientCutoff` implements this localization through a common
coefficient cutoff.

## Results

- `exists_corresponds_acting_trivially`: for a finite family of
  finite-dimensional smooth representations of `Dˣ`, where
  `Module.finrank F D = n ^ 2`, there are `x ∈ GL_n(F)` and a regular
  `x' ∈ Dˣ` with `Corresponds F D x x'` at which every member of the family
  acts by the identity.
- `exists_matching_tests_trace_eq_finrank`: for such a family of admissible
  representations and any Haar measures `μ` on `GL_n(F)` and `μ'` on `Dˣ`,
  there are matching tests `f`, `f'` with `f` supported on the regular
  elliptic set and `f'` on the regular set such that the trace of every
  member of the family on `f'` is its dimension. It assumes
  `DivisionRegularTransferStatement.{0}` and
  `DivisionMatchingIntegralStatement.{0}`.
- `not_forall_matching_trace_sum_eq_zero`: under the same assumptions, a sum
  `∑ i, tr (τ i)(f₁') · (m i · tr (σ i)(f₂'))` over a finite type with an
  index `i₀`, of irreducible finite-dimensional admissible representations
  with positive multiplicities, does not vanish for all pairs of matching
  tests at the two places.
- `HasTwoPlaceTraceIdentity F D r B`: the conclusion of
  `DivisionTwoPlaceTraceIdentityStatement` at one local field `F`, one central
  division algebra `D` of dimension `(r + 1)²` and one representation `B` of
  `Dˣ` (a second local field and division algebra, the split family indexed by a
  type with at most one element, the division family, the Haar measures and the
  trace identity on matching tests).
- `hasTwoPlaceCharacterIdentity_of_traceIdentityAt`: for one `F`, `D`, `B` with
  `F` of characteristic zero, `HasTwoPlaceTraceIdentity F D r B` and
  `DivisionMatchingIntegralStatement.{0}` give the two-place character identity
  `HasTwoPlaceCharacterIdentity (r + 1) B`.
- `divisionTwoPlaceIdentity_of_traceIdentity`: the reduction itself.

## Proof

*Trivially acting regular element.* The kernels of the finitely many smooth
representations are open, so their intersection `U` is an open neighbourhood
of `1`. `exists_isRegular_mem` gives a regular `x' ∈ U` and
`exists_corresponds_of_finrank` a corresponding `x ∈ GL_n(F)`.

*Tests with dimension traces.* At `x'` every member `τ i` acts by `1`, so
`hasCharacterValue_trace` gives the character value `tr τ i(x') = dim τ i`
on a neighbourhood `V i` of `x'`. The theorem `exists_normalized_matching_tests`
of `Langlands.JacquetLanglands.TransferInputs.TwoPlaceTraceLocalization`
gives matching tests `f`, `f'` with `f'` supported in `⋂ i, V i` and total
mass one, so the trace of `τ i` on `f'` is `dim τ i`.

*Positivity.* Evaluating the sum on such tests at both places gives
`∑ i, dim τ i · (m i · dim σ i)`. The term `i₀` is positive because irreducible
representations are nonzero and `m i₀ > 0`, so the sum is not zero.

*One input.* `hasTwoPlaceCharacterIdentity_of_traceIdentityAt` makes the
following argument for one `F`, `D`, `B`. The irreducible smooth representations
of `Dˣ` and `D₂ˣ` are finite dimensional. If the split index type `J` is empty,
the trace identity says that the division side vanishes for all matching tests,
contradicting `not_forall_matching_trace_sum_eq_zero`. Otherwise `J` has exactly
one element `j`, and `hasTwoPlaceCharacterIdentity_of_matching_trace_sum` turns
the trace identity into the character identity.

*The reduction.* `divisionTwoPlaceIdentity_of_small`, applied with
`twoPlaceDivisionGlobalization`, reduces the statement to fields and carriers
in `Type`, and `divisionTwoPlaceIdentity_of_finiteOrder` reduces it further to
a central character of finite order. The degree-one case is handled there, so
the degree is `r + 1` with `0 < r`. The trace identity then provides `F₂`,
`D₂`, the split family indexed by `J`, the division family and Haar measures.
The irreducible smooth representations of `Dˣ` and `D₂ˣ` are
finite-dimensional by `irreducibleDivisionUnitsFiniteDimensional`.

- If `J` is empty, the split side is zero for all matching tests, which
  contradicts `not_forall_matching_trace_sum_eq_zero` (with
  `divisionRegularTransfer`).
- If `J` has an element `j`, it is its only element, so the split side is the
  single product `tr (π₁ j)(f₁) · tr (π₂ j)(f₂)`. Then
  `hasTwoPlaceCharacterIdentity_of_matching_trace_sum` turns the trace
  identity into the character identity with square-integrable split factors.

## Sources

- P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres
  centrales simples p-adiques*, in J. N. Bernstein, P. Deligne, D. Kazhdan,
  M.-F. Vignéras, *Représentations des groupes réductifs sur un corps local*,
  Hermann, 1984, pp. 33–117. Registered as
  `bdkv-1984-representations-local-field` (printed page = PDF page − 4):
  §B.1.b (matching-test trace identity) and §B.1.c (strong multiplicity one;
  genericity and elliptic nonvanishing imply square integrability), printed
  p. 79; the opening of §B.1.f (pointwise product character equation),
  printed p. 81.
- A. I. Badulescu, *Correspondance de Jacquet-Langlands pour les corps locaux
  de caractéristique non nulle*, Ann. Sci. École Norm. Sup. (4) 35 (2002),
  695–747. Registered as `badulescu-2002-jl-char-p`: §5, proof of
  Proposition 5.8, printed p. 734 (passage from traces to character values
  by small matching tests).
