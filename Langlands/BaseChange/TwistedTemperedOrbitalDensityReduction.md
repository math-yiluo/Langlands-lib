# Twisted tempered orbital density from adelic localization and two-block descent

The module `Langlands.BaseChange.TwistedTemperedOrbitalDensityReduction` proves
`TwistedTemperedOrbitalDensityStatement` at all universes `u, v, uW` from two propositions
taken as hypotheses: the adelic localization statement
`GeneralLinearWeilAdelicLocalizationStatement.{0}` and pointwise two-block descent
`TwoBlockTwistedOrbitalDescentStatement.{u, v}`. The density statement is Arthur–Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989),
Chapter 1, Proposition 2.7 (printed pp. 15–17), for nonarchimedean local fields of
characteristic zero. Here `E` is a cyclic `F`-algebra with generator σ of order `l`
(`IsCyclicAlgebra σ l`).

## Declarations

- `twoBlock_size_lt N k hk hkN i`: both blocks of the two-block shape `(k, N - k)`, with
  `0 < k < N`, have size less than `N`.
- `twistedTemperedOrbitalDensityAt_of_localization_of_descent hL hD F E σ l hE`: for every
  `n > 0`, `TwistedTemperedOrbitalDensityAt F E σ l n hE` holds. This is the assertion of the
  density statement at rank `n` for fixed `F`, `E` and σ, defined in
  [LeviTwistedTemperedOrbitalDensity](LeviTwistedTemperedOrbitalDensity.md).
- `twistedTemperedOrbitalDensity_of_localization_of_descent hL hD`:
  `TwistedTemperedOrbitalDensityStatement.{u, v, uW}`. It follows from the previous theorem
  through `twistedTemperedOrbitalDensityStatement_iff`.

## Lean proof

The proof is by strong induction on `n = r + 1`. Fix a Haar measure `μ` on `GL_n(E)` and a
Schwartz–Bruhat function `φ` whose twisted traces vanish for all irreducible admissible
tempered representations with carriers in `Type uW` and all their σ-intertwiners. Let `δ`
be σ-regular, with a right Haar measure on its σ-centralizer and a compatible quotient
measure.

1. If `δ` is σ-elliptic, `sigmaEllipticOrbitalIntegral_eq_zero_of_tempered` gives the
   vanishing of its σ-orbital integral. Its proof is the global argument of
   [SigmaEllipticTemperedOrbitalVanishing](../TraceFormula/SigmaEllipticTemperedOrbitalVanishing.md),
   and it uses the localization statement.
2. Otherwise `E` is a nonarchimedean local field of characteristic zero
   (`LocalField.FiniteExtension.isLocalField_of_isModuleTopology`, and the injective algebra
   map from `F`). `exists_levi_twistedOrbitalIntegral_of_not_sigmaElliptic`, applied with the
   descent hypothesis, gives `0 < k < n`, the two-block shape `B = (k, n - k)`, an element
   `d` of the Levi `B.Levi E` and regular semisimple `m_i` in `GL_{n_i}(F)` with
   `cyclicNorm σ l (d i) = baseChange F E (n_i) (m i)`. It also gives a Haar measure on the
   twisted centralizer of `d` and a quotient measure compatible with
   `orbitalDescentLeviHaar E B`. The σ-orbital integral of `φ` at `δ` equals a scalar times
   the Levi twisted orbital integral at `d` of the normalized twisted constant term
   `normalizedTwistedParabolicConstantTerm E B σ φ`.
3. `twistedDistribution_eq_zero_of_tempered` extends the vanishing of the twisted traces of
   `φ` from irreducible tempered representations to all irreducible admissible ones. In
   particular the traces vanish on every irreducible unnormalized induction from an
   irreducible admissible σ-stable representation of the Levi. Then
   `twistedDistribution_blockTensor_constantTerm_eq_zero` in
   [ProperInducedTraceBridge](ProperInducedTraceBridge.md) makes the twisted traces of the
   constant term vanish on all tensor products of irreducible admissible tempered block
   representations with their σ-intertwiners.
4. Each block `d i` is σ-regular: its norm equals the base change of the regular semisimple
   `m i` (conjugating element `1`). The induction hypothesis holds at both block sizes by
   `twoBlock_size_lt`. `leviTwistedTemperedOrbitalDensity_of_blocks` then makes the Levi
   twisted orbital integral of the constant term vanish, so the σ-orbital integral of `φ` at
   `δ` vanishes.

The case split on σ-ellipticity is made inside the induction step. The elliptic case uses no
induction hypothesis.

## Relation to the literature

Arthur–Clozel first reduce to elements with elliptic norm (Chapter 1, proof of
Proposition 2.7, printed p. 16). For a nonelliptic norm they combine a descent formula with
the twisted character of a representation induced from a σ-stable representation of a Levi
subgroup `M`, and they assume the proposition for `M`. They treat the elliptic case by a
global argument with the simple twisted trace formula (printed pp. 16–17). In this module
the representations induced from the Levi are reached through the tempered continuation
`twistedDistribution_eq_zero_of_tempered`, and the Levi step uses the density on the blocks,
as in Henniart–Lemaire, *Changement de base et induction automorphe pour GLₙ en
caractéristique non nulle* (2011), II.5.14, Proposition 1 and its use on a Levi subgroup in
the proof of Proposition 2 (2) (printed pp. 114–117). Here the descent is pointwise, from
the two-block descent formula of Henniart–Lemaire II.4.5 (1) (printed p. 86), and the
rank-specific predicate `TwistedTemperedOrbitalDensityAt` organizes the induction on the
rank. The registered sources are `arthur-clozel-1989-base-change` (SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`) and the Henniart–Lemaire
memoir (SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`).
