# Returning to the original parabolic for quasi-split even special orthogonal groups

`Langlands.Global.EvenOrthogonalGroupScheme.EvenOrthogonalGlobalNormalizationIdentityStatement`
combines Arthur's global scalar identity (2.3.16) for `P'' = P` with the
archimedean cases of (2.3.15). It states an equality on automorphic forms.
The distinguished finite place `u` enters through two Artin normalizing
factors. The equality involves no local intertwining operator at `u`.

## Groups and inducing data

Take a number field `K`, `m ≥ 0`, `d ∈ Kˣ`, and `G = evenSO K m d` of
dimension `2m + 2` in its defining representation. Cuts `c` of `m` give
blocks of widths `n_k = c.width k`. The two chamber weights `e,e'` of
`c` specify parabolics `P,P'` with common Levi

\[
 M = \prod_k GL_{n_k} \times G_-, \qquad G_- = SO_{2(m-c.\mathrm{last})+2}(d).
\]

Use the root presentations `r,r'`, split tori, connected reductivity,
parabolic, Levi, multiplication and radical hypotheses of
`EvenOrthogonalArchimedeanExpansionStatement`. Use its common maximal
compact `𝒦` with the two Iwasawa decompositions, closed matrix embedding,
smoothness and differential calculus. Each `Pi k` is an irreducible summand
of the GL cuspidal space in `D (n_k)`. The residual space `Pm` is a nonzero
closed, invariant, topologically irreducible subspace of the quotient
`L²` of `G_-`, with the indicated split central torus, character lattice
conditions and right invariant norm-one measure. The form `φ` is automorphic
on the parabolic quotient for `P`. `IsInducedFromSlices` requires invariance
under its radical and a finite sum of products of continuous representatives
from the specified summands on each Levi slice, with the half modulus.

Let `λ ∈ X*(P) ⊗ ℂ` and denote by `λ'` its transport through `M` via
`weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he')`.
The two chambers have different regularity tests, each with the root
presentation belonging to its own parabolic.

## Finite factors

The residual summand has a generic global parameter `Pc` in the sense of
`IsGenericGlobalParameter`, consisting of distinct cuspidal GL summands
of positive degrees `Nc l` with sum `2(m - c.last) + 2`. Use the hypotheses
of `EvenOrthogonalPartialNormalizationStatement` at finite `v ≠ u`.

* The residual subgroups `Kf v` are special maximal compact and agree with
  the integral model cofinitely. `IsSphericalLeviDatum` specifies the GL
  and residual Hecke characters using `s v` and `tm v 0`, and the twists
  `tm v λ` on the residual minimal parabolic.
* `B v` gives spherical coordinates, including square class scaling,
  the discriminant character and a splitting root. `IsSphericalBlockPair`
  uses the twisted Satake coordinates and the trace test on the full Weil
  group times `SL₂`. At a nonsplit place the two binary terms are the
  trivial and discriminant characters. At a split place the root selects
  the isotropic line. This includes places where a binary residual group
  splits even though it is nonsplit at `u`.
* When the discriminant character is ramified, assume existence of a full
  GL correspondence on the chart field. This permits application of the
  ramified clause of `IsGenericGlobalParameter`, quantified over all such
  correspondences. The chart's discriminant times the square of its scale
  maps to `d`, and has the same discriminant character.

Use a separate chart `U : FinitePlaceData d u` at `u`. Put `F = U.F` and
`du = U.dv`. Fix an extension field `L` of characteristic zero and a root
`z` of `du` in `L`. Use a full correspondence `cGL` over `F`. The
irreducible admissible representations `σ k` and `σ' l` at `u` map
nontrivially and equivariantly into `Pi k` and `Pc l` respectively, using
`U.eF` and the one-place GL inclusions. The two auxiliary definitions are
as follows.

* `placeBlockCharacter he u U.eF λ k g` evaluates the parameter character
  on `chamberLeviPoint he` with `g` placed in block `k` at `u` and identity
  elsewhere. This character twists `σ k` to `σt λ k`.
* `IsComponentLeviParameter F du c z cGL (σt λ) ρ' (X λ)` uses the split
  centre of `Even.level ⟨c, none⟩ z`. It requires `du` nonsquare if
  `c.last = m`. For every index `i` in block `k`, restriction of `axis i`
  gives the weight with parameter attached by `IsGLParameterOf` to
  `σt λ k`. The negative weight has the dual class. The zero weight is
  equivalent to the sum of the `ρ' l`, expressed by a reindexing and a
  single simultaneous change of basis for every matrix value. The `ρ' l`
  are the GL parameters of `σ' l` through `Correspondence.baseWeilEquiv`.

This is the block case of the weight description in
`EvenOrthogonalLeviParameter`, allowing complex twists. The restriction
on the binary case is essential here. A split residual `SO₂` at `u` would
supply two nonzero weights. In the stated range `G_-` is semisimple or a
globally anisotropic torus, so `λ` is trivial on the residual group.

`ArthurNormalization.BlockPairs` converts `X λ` to the pairs `pair_u λ`.
Write `a_u(λ)` for `chamberNormalizingFactor` at `U.F` with `hz`, `C_u`,
labels `-e',-e` in that order, `wt`, `pair_u λ` and its continuity witness.
For `v ≠ u` put `a_v(λ) = sphericalEulerFactor (B v) he he' wt (pair v λ) (cont v λ)`.
Write `a'_v` for the reverse at every finite place, exchanging the chambers
with the pairs unchanged. Opposite weight spaces of the dual Lie algebra
are dual under its invariant pairing. The target label comes first in
the raw forward factor because `artinFactorPair` dualizes geometric inputs.
Both orders occur together at `u`. The deformation is already in the pairs,
so the extra exponent vanishes for arbitrary `wt`.

The chart characters at `u` and away from `u` come from one rational scale
`b ∈ Kˣ` of the standard global character. `IsBaseCharacter` relates them to
the factor conventions. Use `IsPinnedAwayMeasure` and `IsFubiniCompatible`
in **each** direction. These fix the masses away from `u` and relate the
archimedean measure to the global measure, the given measure at `u` and
the finite measure away from `u`. Thus the archimedean product has the
normalization from the same global character. Indeed the global measure
normalized by rational covolume one decomposes using the self-dual measures
by the product formula. The changes of binary coordinates and the local
measure factors compensate as in `EvenOrthogonalPlaceMeasureExistenceStatement`.
With the finite measures fixed, testing on products determines the remaining
quotient measure.

## Equality and derivation

Take any two meromorphic continuations `f,f'` of the products of `a_v,a'_v`
over finite `v ≠ u`, in the precise `HasProd` sense of
`EvenOrthogonalPartialNormalizationStatement`. One threshold works for
both tests, forward at `λ` and reverse at `λ'`, each in its own region.
Take any two finite meromorphic expansions of the archimedean integrals
as in `EvenOrthogonalArchimedeanExpansionStatement`. Write `c_j(λ)` for
`coeff j λ`, `d_{jl}(μ)` for `coeff' j l μ`. The forward expansion uses
functions `ξ j`, and each reverse expansion uses the common list `χ l`.
The reverse integrals of `ξ j` must converge absolutely sufficiently deep
in the reverse chamber, with a threshold allowed to depend on `j`.
All meromorphic functions have the indicated coordinate domains.

There exists a set `D₀` open and dense in linear coordinates such that for
all `λ ∈ D₀` and **all** `x ∈ G(𝔸_K)`,

\[
 a_u(λ)a'_u(λ) f(λ)f'(λ)
 \sum_j c_j(λ) \sum_l d_{jl}(λ')\,χ_l(x) = φ(x).
\]

The derivation uses three steps.

1. For independent regular parameters `λ,μ` apply the reverse integral to
   the forward expansion. Its finite height factor passes through because
   the finite argument stays fixed. Absolute convergence permits termwise
   integration. The result continues in the two parameters as the double
   sum with both finite height factors. On `μ = λ'` these factors cancel,
   since transport back through `M` returns `λ`. This explains why the
   displayed sum represents the continued archimedean composite even when
   the two initial convergence regions do not intersect on this diagonal.
2. At almost all places the residual standard multiset is that of the
   isobaric sum of `Pc l`. With moving roots the residual degree is strictly
   smaller than the ambient degree. Arthur's classification for this
   smaller group and strong multiplicity one for GL identify its standard
   lift with that sum. For an anisotropic binary torus this is the character
   transfer from the quadratic extension. In particular the residual
   parameter is self-dual and gives the required archimedean packets.
   Clause (2.3.15) at infinity makes the double sum equal to the product
   of the two archimedean normalizing factors times `φ(x)`.
3. The moving roots give Rankin–Selberg factors between blocks and against
   the residual standard lift, and exterior squares within blocks. The
   local matches include the ramified discriminant places. The functional
   equations in (2.3.16) give product one for the two completed scalars.
   Removing the archimedean factors leaves exactly the multiplier in the
   display. With no cuts the separating root sets are empty and the
   composite is the identity directly. The finitely many coefficient
   families and continued factors are independent of `x`, so their regular
   sets give a common open dense set.

The module states this consequence without proving it. The sources are
J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3,
pp. 82–86, especially (2.3.13)–(2.3.16) and the use of Theorem 1.5.2 in
lower degree, and his *Intertwining operators and residues I. Weighted
characters*, J. Funct. Anal. 84 (1989), Theorem 2.1 (R2), p. 28,
Proposition 3.1, p. 36, and the Appendix. For the GL identification see
H. Jacquet and J. Shalika, *On Euler products and the classification of
automorphic forms II*, Amer. J. Math. 103 (1981).
