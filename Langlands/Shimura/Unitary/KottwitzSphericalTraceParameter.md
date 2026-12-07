# The trace of the right-frame spherical test function at a principal-series parameter

The module proves one public theorem in `Langlands.Shimura.KottwitzLocal`:

`sphericalHeckeTrace_eq_rootPowerSum_framePolynomialOf hΦ B hconj hunr π hπ ξ hξ s t ht`.
Let `B : SphericalBaseChange hΦ D` be a spherical base change for a test datum
`D : TestDatum c θ nfun j` at an unramified chart `c` (split or nonsplit) of
`LocalPoints σ (rationalPrimePlace p)`, let `nfun` satisfy `nfun i + nfun (ī) = n` (`hconj`)
and let `K` be unramified at `p` (`hunr`). Let `L` be a field of characteristic zero and `π`
an admissible smooth representation over `L`. Let `ξ : c.torus →* (AlgebraicClosure L)ˣ` be a
principal-series parameter of `π` (`c.HasPrincipalSeriesParameter π ξ`), `s` a square root of
`p` in `L̄ = AlgebraicClosure L`, and `t` a normalized lift of `ξ` (`IsNormalizedLift c θ s ξ t`).
Then

```
algebraMap L L̄ (sphericalHeckeTrace π.representation B.fj)
  = rootPowerSum (kottwitzFramePolynomialOf θ hΦ nfun hconj s t) j .
```

In words: the image in `L̄` of the trace of Kottwitz's function `f_j` on the level-fixed
vectors of `π` is the `j`th root power sum (with multiplicity) of the right-frame Kottwitz
polynomial attached to `s` and `t`. This is the unitary similitude form of Kottwitz,
*Shimura varieties and twisted orbital integrals*, Math. Ann. 269 (1984), Theorem 2.1.3 and
(2.2.1), and of Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §5, printed p. 662 (`tr π_p(f_j) = tr(Φ_v^j)`).

## Relation to `sphericalTraceIdentity`

`sphericalTraceIdentity` (module `KottwitzSphericalTraceProof`) proves the same trace formula
for a polynomial `P ∈ L[X]` that is already known to be a right-frame Kottwitz polynomial of
`π` (`IsKottwitzFramePolynomial`). The theorem here assumes no such `P`: it is stated directly
at a principal-series parameter over `L̄` and its normalized lift, with the frame polynomial
`kottwitzFramePolynomialOf θ hΦ nfun hconj s t` over `L̄`. It is the form needed to show that
this polynomial has coefficients in `L` (module `KottwitzFramePolynomialExistenceReduction`).
The calculation in this module gives the identity in `L̄`.
`KottwitzSphericalTraceProof` uses it and transports the root power sum to each splitting field. The Satake coefficient
lemmas `sum_weighted_mapDomain` and `SphericalBaseChange.mapDomain_baseExponent_of_satake_eq`
are public and come from the module `KottwitzSatakeCoefficients`.

## Conventions

The conventions are those of `KottwitzSphericalTraceProof.md`. `sphericalHeckeTrace` is the
trace of a rational bi-invariant function acting through `heckeAct` on the level-fixed
vectors over `L`. For every rational cocharacter `a`, `IsNormalizedLift` says
`cocharPairing t a = ξ(a(p)) * s^(twoRhoPairing a)`, so the coset with Iwasawa exponent `a`
has weight `ξ(a(p)) = s^(-twoRhoPairing a) * cocharPairing t a`. `B.satake_eq` relates the
base and extension Satake transforms through the norm `normCochar` of length
`r = localDegree p θ nfun * j`.

## Proof

*Base trace* (`sphericalTrace_base_sum`). Each coset `q` of the chart level has a Borel
representative whose torus projection is the cocharacter point `a(p)` of its Iwasawa
exponent `a` (`baseBorelRepresentative`, from `baseCocharPoint` and
`baseUnipotent_projection`). Evaluation at the identity is injective on the level-fixed
vectors of the principal series, and a bi-invariant function acts on them by the scalar
`∑_q (coefficient of q) * ξ(a_q(p))` (`induction_hecke_scalar`). Since the fixed-vector map
of a smooth subquotient is surjective in characteristic zero
(`Compact.CharZero.fixedVectorMap_surjective`), the fixed vectors of the scalar extension of
`π` to `L̄` have dimension at most one and the same scalar action
(`quotient_induction_hecke`); they are nonzero by the principal-series hypothesis. The
equivalence `fixedVectorsBaseChangeEquiv` intertwines the Hecke actions
(`fixedVectorsBaseChangeEquiv_hecke`) and `sphericalHeckeTrace_baseChange` moves the trace
to `L̄`. Hence the image of the trace of a base function `f` is
`∑_q f(q) * s^(-twoRhoPairing a_q) * cocharPairing t a_q`.

*Satake transfer* (`SphericalBaseChange.mapDomain_baseExponent_of_satake_eq` of the module
`KottwitzSatakeCoefficients`, and `sphericalTrace_extension_sum`). Cancelling the
common factor `√p^(-twoRhoPairing a)` in the complex identity `B.satake_eq` shows that
`B.hom f` and `f` have the same rational coefficient sums when cosets are grouped by base
exponent, respectively by the norm of the extension exponent. These grouped sums are then
weighted by `s` and `t` over `L̄`.

*The minuscule test function* (`grouped_phi_fibre`, `grouped_phi_weights`,
`normalized_fibre_card_pow`, `minusculeSatake_sum`). The fibres of `D.phi` over its
exponents are counted by `card_minusculeFibre` (`p^(r * radicalDimension a)` elements over a
Frobenius-stable minuscule exponent `a`, none otherwise), and
`2 * radicalDimension a = twoRhoPairing a + hodgeDim h` (`two_radicalDimension_eq`) makes
the normalized count equal to `s^(r * hodgeDim h)`. With
`exists_frameBasisWeight_iff_isMinuscule`, the extension sum becomes `s^(r * hodgeDim h)`
times the sum of `cocharPairing t (normCochar … r (frameBasisWeight T))` over the exterior
indices `T` with Frobenius-stable weight. The size `n` is positive by
`positive_size_of_sphericalBaseChange`.

*Frobenius trace.* `trace_frameFrobenius_pow` evaluates the trace of the `j`th power of the
right-frame Frobenius operator to this expression. Over the algebraically closed field `L̄`
the trace of `F^j` is the `j`th root power sum of the characteristic polynomial of `F`
(`trace_pow_eq_rootPowerSum`, through `charpoly_pow` and the sum of the roots of the
characteristic polynomial). Unfolding `kottwitzFramePolynomialOf` and `kottwitzFrameCharpoly`
gives the theorem.
