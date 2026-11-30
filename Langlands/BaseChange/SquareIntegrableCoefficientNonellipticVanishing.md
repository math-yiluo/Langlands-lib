# Nonelliptic vanishing for a square-integrable coefficient

Lean module: `Langlands.BaseChange.SquareIntegrableCoefficientNonellipticVanishing`.

The theorem `squareIntegrableCoefficientNonellipticVanishing` proves
`SquareIntegrableCoefficientNonellipticVanishingStatement.{u, uV}`, with independent universes
`u` for the local field and `uV` for the representation carrier. Let `F` be a nonarchimedean
local field of characteristic zero, `0 < n`, `G = GL_n(F)`, `Z` its center and `μ` a Haar
measure on the Borel central quotient `G ⧸ Z`. Let `π` be irreducible and square-integrable
modulo `Z`, `v` a vector, `ℓ` a smooth functional and `Θ : G → ℂ` invariant under conjugation
at regular semisimple elements. If `Ψ(gZ) = Θ(g) conj ℓ(π(g) v)` defines a `μ`-integrable
function, then the function equal to `0` at regular elliptic `gZ` and to `Ψ(gZ)` elsewhere is
`μ`-integrable with integral `0`.

## The orbital vanishing

The theorem `squareIntegrableCoefficientNonellipticOrbitalVanishing` proves
`SquareIntegrableCoefficientNonellipticOrbitalVanishingStatement` (module
`Langlands.BaseChange.NonellipticCoefficientWeylReduction`): for every Borel Haar measure
`μG` on `G`, every maximal torus `T` of the ordinary Weyl formula (`WeylTorus F n`) with a
Haar measure `μT` and a quotient measure `ν` on `T \ G` compatible with `μG` and `μT`, and
every regular point `t` of `T` that is not regular elliptic,

`∫_{T \ G} conj ℓ(π(x⁻¹ t x) v) dν(x) = 0`.

The proof applies to `f(g) = conj ℓ(π(g) v)`:

1. `f` is measurable: the coefficient `g ↦ ℓ(π(g) v)` is locally constant because `v` is a
   smooth vector (`matrixCoefficient_isLocallyConstant`, with smoothness from the admissibility
   contained in `IsSquareIntegrable`), so it is continuous, and so is its complex conjugate.
2. `squareIntegrableCoefficientConstantTerm` (module
   `Langlands.BaseChange.SquareIntegrableCoefficientConstantTerm`) gives
   `HasVanishingConstantTerms` for the coefficient `g ↦ ℓ(π(g) v)`: for every block shape `B`
   with at least two blocks and every Haar measure `μU` on the unipotent radical of the
   corresponding standard parabolic subgroup, `∫_U ℓ(π(x u y) v) dμU(u) = 0` for all `x, y`.
   Since complex conjugation commutes with the Bochner integral (`integral_conj`), the same
   holds for `f`. Only block shapes with exactly two blocks are used.
3. `twoBlockConstantTermOrbitalVanishing` (module
   `Langlands.BaseChange.TwoBlockConstantTermOrbitalVanishing`) turns these two-block
   constant-term identities for a measurable `f` into `OrbitalIntegralsVanishOffElliptic μG f`:
   the orbital integrals of `f` at regular semisimple, non-elliptic elements vanish for all
   compatible quotient measures on the centralizer quotients.
4. `WeylTorus.integral_ordinaryOrbitMap_eq_zero_of_orbitalIntegralsVanishOffElliptic` (same
   module) identifies the centralizer of a regular point `t` of `T` with `T`, so the inner
   integral of the ordinary Weyl formula at `t` is such an orbital integral and vanishes.

## The quotient integral

`squareIntegrableCoefficientNonellipticWeylReduction` (module
`Langlands.BaseChange.NonellipticCoefficientWeylReduction`) proves that the orbital vanishing
statement implies `SquareIntegrableCoefficientNonellipticVanishingStatement`. Its proof takes
`Φ` to be `Ψ` times the indicator of the complement of the image in `G ⧸ Z` of the open regular
elliptic set, so `Φ` is integrable. By Haar uniqueness `μ` is a positive multiple of the
image in `G ⧸ Z` of a Haar measure `μG` of `G` restricted to the determinant window
`D = {g : 0 ≤ ord(det g) < n}` (`windowMeasure`), so it suffices that the integral over `G` of
the pullback of `Φ` times the indicator of `D` vanishes. The regular semisimple set is conull,
and the ordinary Weyl integration formula (`ordinaryWeylIntegralDecomposition`, with the local
pushforwards `ordinaryWeylHaarLocalPushforwards`) writes this integral as a sum over a set of
representatives of the conjugacy classes of maximal tori `T` of integrals over the regular
points `t` of `T`, weighted by the discriminant, of inner integrals over `T \ G`. Membership in
`D`, regular ellipticity and `Θ` are constant on the conjugacy class of a regular point `t`, so
the inner integrand is a constant times `conj ℓ(π(x⁻¹ t x) v)`. The constant is zero when `t`
is regular elliptic, and otherwise the inner integral vanishes by the orbital vanishing.
Hence `∫ Φ dμ = 0`.

The theorem `squareIntegrableCoefficientNonellipticVanishing` is this implication applied to
`squareIntegrableCoefficientNonellipticOrbitalVanishing`.

## Source

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group*, in Barker and Sally (eds.), *Harmonic Analysis on Reductive Groups*, Progr. Math. 101,
Birkhäuser (1991), §3: Proposition 5 (i), the Selberg principle, printed p. 108 (PDF p. 119),
whose proof (printed p. 109, PDF p. 120) derives the vanishing of the orbital integrals from
the vanishing of the constant terms along proper parabolic subgroups; and the proof of
Theorem 3, printed p. 110 (PDF p. 121), which combines it with the Weyl integration formula.
The Lean proof follows this route, with the descent from proper parabolic subgroups carried
out on proper two-block standard parabolic subgroups of `GL_n`.
