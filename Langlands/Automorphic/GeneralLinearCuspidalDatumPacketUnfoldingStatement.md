# Unfolding of the pseudo-Eisenstein packets of a cuspidal datum of `GL_n`

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumPacketUnfoldingStatement` works in
the namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It states the proposition
`GeneralLinearCuspidalDatumPacketUnfoldingStatement` and does not prove it.

## Statement

Let `F` be a number field whose additive adele quotient is compact, and let `r, k : ℕ`. Let
`d : Fin k → ℕ` with `hd : ∑ j, (d j + 1) = r + 1`, so that `cuspidalDatumShape d hd` is the
ordered block shape with blocks of sizes `d j + 1`. Let `S j : CuspidalOperatorRealization F (d j)`
be cuspidal realizations of the blocks, each trivial on the positive split centre of its block
(`CuspidalPairPoles.IsTrivialOnSplitCentre`). Let `φ` be a section of the datum
(`IsCuspidalDatumSection d hd S φ`), and let `h₀ : (Fin k → ℝ) → ℂ` be smooth (`ContDiff ℝ ⊤`)
and compactly supported. Then there exist

- `f : ContinuousRationalFunctions F (r + 1)` whose values are everywhere those of the packet
  `cuspidalDatumPacket d hd φ h₀`,
- a vector `v` of canonical `L²([GL_{r+1}])` with `IsCanonicalGeneralLinearFormClass F r v f`,
  that is, `v` is the `L²` class of `f`,
- a real number `c > 0`,

such that for every proper rational parabolic `P` of `GL_{r+1}` whose subgroup functor is the block
parabolic `blockParabolic (standardBlockWeight (cuspidalDatumShape d hd).cuts)`, and every vector
`y` of canonical `L²([GL_{r+1}])`:

1. the function `cuspidalDatumUnfoldedIntegrand d hd P y φ h₀` is integrable, for the Haar
   measure of the norm-one adelic group `G¹`, on the fundamental domain
   `LeftCosetSpace.fundamentalDomain` of the rational points
   `generalLinearParabolicRationalNormOne F r P` of `P`;
2. `inner ℂ v y = c * ∫ g, cuspidalDatumUnfoldedIntegrand d hd P y φ h₀ g` over that
   fundamental domain.

The integrand is `conj(h₀(proj H(g)) φ(g)) · y_P(g)`, where `y_P` is the constant term of `y`
along `P` (`properParabolicPositivePeriod`, as in `HasVanishingStandardBlockL2ConstantTerm`). The
definitions are in the module `Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedPairing`.
Mathlib's inner product is conjugate-linear in its first argument, so `inner ℂ v y` is the
integral of `conj(v) · y`.

The constant `c` accounts for the normalizations of the measures. These are the measure
`canonicalMeasure` of the quotient by the positive split centre, the Haar measure of `G¹`, and
the mass-one measure of the quotient `U(F) \ U(𝔸)` used by the constant term. The statement only
asserts that `c` is positive and independent of `y`. For `k = 1` there is no such `P`, and the
statement reduces to the existence of `f` and `v`.

## Relation to the literature

C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge
University Press, 1995 (`moeglin-waldspurger-1995-spectral-decomposition`), file
`06.1_pp_78_100_Definitions.pdf`:

- II.1.10, pp. 95–98 (PDF pp. 18–21), Proposition: for a cuspidal datum, the series defining the
  pseudo-Eisenstein series `θ_φ` converges absolutely, uniformly on compact sets, and `θ_φ` is
  square integrable modulo the centre when the central character is unitary. The proof bounds
  `∑_γ |eF(φ)(γg)|`, so the same estimate applies to the series of `|φ|`.
- II.1.12, pp. 99–100 (PDF pp. 22–23), proof of the Theorem: for `f ∈ L²` the scalar product of
  `f` with `θ_φ` unfolds to the integral over `P(k)U(𝔸)Z_G \ G` of the constant term `f_P` against
  `φ`.

The proposition is this unfolding for the packets of the Library, which use cusp forms of the
blocks and a smooth compactly supported profile of the projected block height. It is a derived
statement. Here is why it holds; this module proves none of it.

- Because each `S j` is trivial on the positive split centre of its block, a positive
  archimedean scalar `a` leaves the products of block forms unchanged. It shifts the block height
  along the central direction `(d j + 1)_j`, which `cuspidalDatumCentreProjection` removes. The
  packet is therefore invariant under the positive split centre and defines a function on the
  quotient that carries `canonicalMeasure`.
- By II.1.10 the packet series converges absolutely and locally uniformly, so the packet is
  continuous and left invariant under `GL_{r+1}(F)`. It is square integrable, and the series of
  absolute values `θ_{|ψ|}`, for `ψ = h₀(proj H) φ`, is square integrable as well.
- For `y ∈ L²`, the Cauchy–Schwarz inequality bounds `∫ θ_{|ψ|} |y|`. Fubini's theorem then
  unfolds the integral over `GL_{r+1}(F) \ G¹` to the integral of `conj(ψ) y` over
  `P(F) \ G¹`. Integrating over the fibres `U(F) \ U(𝔸)`, whose measure has mass one, replaces
  `y` by its constant term `y_P`, since `ψ` is left `U(𝔸)`-invariant. The same bound gives the
  integrability in (1).

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermReduction` proves that
this proposition and `GeneralLinearCuspidalDatumUnfoldedDetectionStatement` together imply
`GeneralLinearCuspidalDatumConstantTermStatement`.
