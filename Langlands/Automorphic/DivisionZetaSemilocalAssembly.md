# The semilocal zeta comparison from the global and local functional equations

The Lemma of Deligne, Kazhdan and Vignéras, *Représentations des algèbres
centrales simples p-adiques* (1984), B.1.e, printed pp. 80–81, compares
two automorphic representations of the units of a central division
algebra that have the same local components outside a finite set of
places. It divides their global functional equations, written with
partial `L`-functions and products of local `ε`-factors as in Corollary
13.8 of Godement and Jacquet, *Zeta Functions of Simple Algebras*,
LNM 260 (1972), printed p. 179, and cancels the common factors. This
module carries out a comparison of the same kind with global zeta
integrals instead of `L`-functions. It divides two instances of the
global zeta functional equation `Z(Φ, s, f) = Z(Φ̂, n - s, f̌)` of
Theorem 13.8 of Godement and Jacquet, printed p. 179, for product tests
and coefficients as in the proof of Corollary 13.8, printed pp. 180–181,
and cancels the local factors outside a finite set. Dividing requires a
direct zeta integral that is nonzero at some point; this input is
derived, by positivity, in `DivisionZetaDirectTestNonzero`. The module
reduces the semilocal comparison to the global functional equation and
two local statements about nonsplit simple algebras, and it proves none
of these three.

## Statement

`DivisionZetaSemilocalAssemblyStatement` is the implication

`DivisionGlobalZetaFunctionalEquationStatement →
NonsplitAbsolutelyCuspidalZetaDataStatement →
IdempotentInductionZetaDataStatement →
DivisionOutsideComponentsSemilocalZetaComparisonStatement`,

and `divisionOutsideComponentsSemilocalZetaComparison_of` proves it.

- `DivisionGlobalZetaFunctionalEquationStatement` is the global
  Godement–Jacquet equation for a central division algebra `A` over a
  number field: for each irreducible summand of `L²` of the unit group,
  each Schwartz–Bruhat test `Φ` on `𝔸_F ⊗_F A` and each coefficient
  `f(g) = ⟨y, R(g) x⟩` with `x`, `y` in the summand, the zeta integrals
  `Z(Φ, s, f)` and `Z(Φ̂, s, f̌)`, with `f̌(g) = f(g⁻¹)`, converge for
  `Re s > n`, where `n` is the reduced degree. They have meromorphic
  continuations `Z` and `Zd`, analytic on that half-plane, with
  `Z(s) = Zd(n - s)` as meromorphic germs. The Fourier transform uses the
  standard character and the self-dual measure.
- `NonsplitAbsolutelyCuspidalZetaDataStatement` gives the local zeta data
  (convergence, rationality in `q^{-s}`, local functional equation) of
  the irreducible admissible absolutely cuspidal representations of a
  nonsplit central simple algebra over a `p`-adic field.
- `IdempotentInductionZetaDataStatement` says that the zeta data pass to
  representations induced from the maximal parabolic subgroup of an
  idempotent.
- `DivisionOutsideComponentsSemilocalZetaComparisonStatement` is the
  conclusion. Let `A` be a central division algebra of dimension
  `(r + 1)²` over the number field `E` whose unit group scheme `G'` is
  connected reductive. Fix a finite set `Ω` of finite places, charts
  `s p : E_p ⊗_E A ≃ M_{r+1}(E_p)` and characters `χ p` of the spherical
  Hecke algebra for `p ∉ Ω`, and an irreducible representation `σ` of
  `G'(E_∞)` on a Hilbert space. Let `T` and `T₁` be irreducible summands
  of `L²([G'])` with these components outside `Ω`
  (`IsOutsideComponentsMember`). Then there are a finite set `S ⊇ Ω` of
  finite places, nontrivial additive characters `ψ w` and additive Haar
  measures `meas w` at the places `w ∈ S`, the same for `T` and `T₁`, and
  rational functions `R w ≠ 0`, `R' w` and `R₁ w ≠ 0`, `R₁' w` that are
  continued local zeta integrals of a test and of its Fourier dual for
  coefficients of `T` and of `T₁` (`IsMemberZetaPair`). For a nonzero
  constant `c` and all large real `t`,
  `∏_{w ∈ S} R' w (q_w^{-(1-t)}) / R w (q_w^{-t}) =
  c ∏_{w ∈ S} R₁' w (q_w^{-(1-t)}) / R₁ w (q_w^{-t})`.

## Proof

The division hypothesis makes `A` a nontrivial simple ring, and
`dim A = (r + 1)²` gives reduced degree `r + 1`. Write `G` for the unit
group scheme, `T₀ = T`, `T₁` for the two summands, and `i ∈ {0, 1}`.

**Finite block.** At every finite place `p` choose a local occurrence of
each summand (`nonempty_divisionZetaFiniteOccurrence`): an admissible
irreducible representation `ρ_{i,p}` of `G(F_p)` with a nonzero
intertwining map into `T_i`. `finiteAlgebraIntegralSplitTail` gives a
finite set `S₀ ⊇ Ω`, charts `t p` for `p ∉ S₀` and compact open subgroups
`U p ⊆ G(F_p)`. The family `U` is uniformly integral, every adelic point
lies in `U p` for almost all `p`, `U p` is the integral level of the
chart `t p` for `p ∉ S₀`, and the integral matrices under `t p` are the
elements with integral coordinates in the scalar basis.
`exists_tailProjection_ne_zero` gives, for each summand, a finite set
`Q_i` such that the projection onto vectors fixed by `U p` for all
`p ∉ Q_i` is nonzero on `T_i`. Let `S` be the union of `S₀`, the finite
set `standardGlobalAdditiveSupport F` containing the places where the
standard additive character is ramified, `Q_0` and `Q_1`. Enlarging the set keeps the tail projections nonzero
(`tailProjection_comp_of_subset`).

**Places outside `S`.** By `divisionMemberSphericalOccurrence`, applied
to the components of `T₀` and `T₁` at `p ∉ Ω`, the two local models are
equivalent and each has a one-dimensional space of `U p`-fixed vectors.

**Factorized coefficients.** The summands share `σ`. Choose a unit vector
`v` of the Hilbert space of `σ`, and let `α(a) = ⟨v, σ(a) v⟩`. It is
continuous and `α(1) = 1`. For each summand,
`divisionZetaMemberCoefficientProduct` gives local functionals `ℓ_{i,p}`
and vectors `w_{i,p}` with `ℓ_{i,p}(w_{i,p}) = 1` and smooth finite-rank
operators `ℓ_{i,p} ⊗ w_{i,p}`. For `p ∉ S` this operator is the action of
the normalized indicator of `U p`. It also gives vectors `x_i`, `y_i` of
`T_i` with global coefficient
`⟨y_i, R(a) x_i⟩ = ∏_p c_{i,p}(a_p) · α(a_∞)`, where
`c_{i,p}(g) = ℓ_{i,p}(ρ_{i,p}(g) w_{i,p})`. For `p ∉ S`,
`unitLevel_coefficient_one` shows `c_{i,p} = 1` on `U p`, and
`sphericalCoefficientTransport` shows `c_{0,p} = c_{1,p}`, since the
models are equivalent and both rank-one operators are the same
normalized average.

**Local tests on the block.** At every finite place,
`memberRankOneZetaCoefficient` extends `c_{i,p}` to a function on
`F_p ⊗_F A` that vanishes off the units. Transported to the units of
`F_p ⊗_F A`, this is a coefficient of an admissible irreducible
representation that equals `1` near the identity. `exists_finiteZeta_test_pair`
gives a compact open set `W_{i,p}` of units containing `1`, on which the
coefficient and the local reduced-norm modulus are `1`
(`finiteReducedNormAbs_eq_one_of_regularDet`). Its indicator `φ_{i,p}` has
a nonzero constant direct continuation `R_{i,p}` and a dual continuation
`Rd_{i,p}` for the standard character `finiteZetaCharacter F p` and the
basis measure `finiteZetaAddHaar F A p`. By
`divisionMemberRankOneZetaCoefficient` the extended coefficient is a
coefficient of `T_i`, so `(R_{i,p}, Rd_{i,p})` is a member zeta pair.

**Global comparison.** Outside `S` the two families of local coefficients
agree, so the complementary coefficient factors of the two summands
agree (`adelicCoefficientProduct_complement_eq`).
`exists_infiniteZetaTestProduct` chooses archimedean Schwartz tests whose
product is nonnegative, equal to `1` at the identity and supported where
`Re α > 0`. `divisionZetaTestProduct` assembles the global tests `Φ_i`
from these archimedean tests and the local tests `φ_{i,p}` at `p ∈ S`. It
also factors `Φ_i` and its Fourier transform on the finite block, with
complementary factors independent of `i`. `divisionZetaDirectTestNonzero`
gives a point where the direct continuation for `T₀` is analytic and
nonzero. `divisionZetaFactorizedComparison`, applied to the global
functional equation for the two summands, then gives the equality of the
two products of quotients over `S` for all large real `t`.

The conclusion takes `ψ w = finiteZetaCharacter F w`,
`meas w = finiteZetaAddHaar F A w` (an additive Haar measure), the pairs
`(R_{0,w}, Rd_{0,w})` and `(R_{1,w}, Rd_{1,w})`, and `c = 1`.
