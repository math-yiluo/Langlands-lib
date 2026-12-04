# Constant terms of `L²([GL_n])` orthogonal to the packets of one block shape

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermStatement` works in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It states the proposition
`GeneralLinearCuspidalDatumConstantTermStatement`, the induction step of the decomposition of
`L²` along cuspidal data. It does not prove it.

## Statement

Let `F` be a number field whose additive adele quotient is compact, `r : ℕ`, and `y` a vector of
canonical `L²([GL_{r+1}])` (`Lp ℂ 2` of `RestrictionSplitCentre.canonicalMeasure`). Let
`d : Fin k → ℕ` with `hd : ∑ j, (d j + 1) = r + 1`, so that `cuspidalDatumShape d hd` is the
ordered block shape with `k` blocks of sizes `d j + 1`. Let `P = M U` be its standard upper block
parabolic. Suppose that

1. `HasVanishingStandardBlockL2ConstantTerm F r y B'` holds for every ordered block shape `B'` of
   `r + 1` whose cut set strictly contains that of `cuspidalDatumShape d hd`. These shapes are the
   strict refinements of the shape, and their block parabolics are the standard block parabolics
   strictly contained in `P`.
2. For every family `S` of cuspidal realizations `S j : CuspidalOperatorRealization F (d j)` of
   the blocks `GL_{d j + 1}`, each trivial on the positive split centre of its block
   (`CuspidalPairPoles.IsTrivialOnSplitCentre`), `inner ℂ v y = 0` for every vector `v` of the
   packet space `cuspidalDatumPacketSpace F r d hd S`.

Then `HasVanishingStandardBlockL2ConstantTerm F r y (cuspidalDatumShape d hd)` holds: the constant
term of `y` along `P` vanishes almost everywhere.

The predicate `HasVanishingStandardBlockL2ConstantTerm` is defined in the module
`Langlands.Automorphic.GeneralLinearStandardBlockL2CuspidalityStatement`. The packet space, the
closed span of the `L²` classes of the pseudo-Eisenstein packets
`∑_{γ ∈ P(F) \ GL_{r+1}(F)} h₀(proj H(γ g)) φ(γ g)` of the sections `φ` of the datum and the smooth
compactly supported profiles `h₀` of the block height modulo the centre, is defined in the module
`Langlands.Automorphic.GeneralLinearCuspidalDatumPacket`.

For `k = 1` the conclusion holds trivially, since the block parabolic of a one-block shape is the
whole group. The statement therefore needs no hypothesis `1 < k`.

## Relation to the literature

C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge
University Press, 1995 (`moeglin-waldspurger-1995-spectral-decomposition`).

- II.1.12, pp. 99–100 (file `06.1_pp_78_100_Definitions.pdf`, PDF pp. 22–23), Theorem: the
  pseudo-Eisenstein series of the cuspidal data span a dense subspace of `L²(G(k) \ G)_ξ`. In the
  proof, the scalar product of a function `f` with a pseudo-Eisenstein series `θ_φ` unfolds to an
  integral over `P(k) U(𝔸) Z_G \ G` of the constant term `f_P` of `f` along the unipotent radical
  `U` of the standard parabolic of Levi `M` against `φ`. If `f` is orthogonal to all
  pseudo-Eisenstein series, letting `φ` vary shows that the cuspidal component of `f` along `P` is
  zero, and the theorem follows from Remark 2 of I.3.4.
- I.3.4, pp. 45–47 (file `05.3_pp_40_48_Cuspidal_components.pdf`), Proposition and Remark 2: a
  function, or an `L²` function, whose cuspidal components along all standard parabolic
  subgroups vanish is zero almost everywhere. The proof is an induction, and uses that the
  cuspidal components of `f` and of `f_P` along a standard `P' ⊆ P` coincide.

J. Arthur, *Eisenstein series and the trace formula*, Corvallis 1977, Part 1, Proc. Sympos. Pure
Math. 33 (1979) (`arthur-1979-eisenstein-series-trace-formula`), p. 257 (PDF p. 250), Lemma 6:
the orthogonal decomposition of `L²(G(ℚ) \ G(𝔸))` along cuspidal data, by the closed spans of the
pseudo-Eisenstein series of Paley–Wiener functions.

The proposition is the induction step of this argument for the standard block parabolic `P` of
`GL_{r+1}`. It is a derived statement. The following steps explain why it holds. None of them is
proved in this module.

1. Transitivity of constant terms. For a standard block parabolic `Q ⊊ P`, the constant term of
   `y_P` along the standard parabolic `Q ∩ M` of `M` is `y_Q`. Hypothesis 1 therefore makes the
   restrictions of `y_P` to `M(F) \ M(𝔸)` cuspidal: `y_P` equals its cuspidal component along `P`.
2. Unfolding. The inner product of a packet with section `φ` and profile `h₀` with `y` unfolds to
   the integral over `M(F) U(𝔸) A_G \ GL_{r+1}(𝔸)` of `h₀(proj H(g)) φ(g)` against `y_P(g)`.
3. Density. The cuspidal spectrum of `M = ∏_j GL_{d j + 1}` is spanned by products of forms of
   irreducible cuspidal subspaces of the blocks. Twisting `S j` by `|det|^{s_j}` changes a packet
   only through its profile, so the blocks may be taken trivial on their positive split centres.
   As `φ` and `h₀` vary, hypothesis 2 forces the cuspidal component of `y_P` along `P` to vanish,
   hence `y_P = 0` almost everywhere by step 1.

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionReduction` proves that this
proposition and `GeneralLinearStandardBlockL2CuspidalityStatement` together imply
`GeneralLinearCuspidalDatumDetectionStatement`, by induction on the standard block parabolics.
