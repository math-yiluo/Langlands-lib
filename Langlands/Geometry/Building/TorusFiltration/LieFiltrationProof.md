# The Lie filtration of the minimal congruent torus models

`minimalCongruentLieFiltration` proves `MinimalCongruentLieFiltrationStatement`
(`TorusFiltration.MoyPrasadStatements`), at an arbitrary universe `u`.

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F`,
`O = fixedFieldIntegers F` with maximal ideal `𝔪`, and `T` a `K`-torus. The Lie
filtration `t(K)_r = minimalCongruentLie F T hT r` is the Lie lattice of the
constructed smooth model `minimalCongruentModel F T hT r`, whose integral points are
the minimal congruent filtration `T(K)_r`. The theorem asserts three properties for
every such `T`.

## Proof

The three parts are results of the module `TorusFiltration.Lie`:

- **Antitone.** `minimalCongruentLie_antitone`. For `r ≤ s` the model at depth `s`
  has integral points `T(K)_s ⊆ T(K)_r`, so the identity of `T` extends to a
  homomorphism from the model at depth `s` to the model at depth `r` (smooth
  homomorphism extension, KP Corollary 2.10.10), and its differential carries
  `t(K)_s` into `t(K)_r`.
- **Lattices.** `minimalCongruentLie_isLattice`: the Lie lattice of a smooth model is
  a lattice in the Lie algebra (`IntegralModel.lieLattice_isLattice`).
- **Lie congruence.** `smul_minimalCongruentLie h𝔩 r k` proves
  `𝔪 ^ k • t(K)_r = t(K)_{r+k}` from a proof `h𝔩` of
  `IntegralModel.CongruenceModelLieLatticeStatement` (KP Lemma A.5.13(4): the level-`k`
  congruence model of an integral model has Lie lattice `𝔪 ^ k` times the Lie lattice
  of the model). The proof here supplies the theorem
  `IntegralModel.congruenceModelLieLattice` (module
  `IntegralModel.CongruenceModelLieLatticeProof`) for `h𝔩` and takes `k = 1`;
  `pow_one` and `Nat.cast_one` turn the result into `𝔪 • t(K)_r = t(K)_{r+1}`.
  Inside `smul_minimalCongruentLie`, the level-one congruence model of the model at
  depth `r` is smooth with integral points `T(K)_{r+1}` by the congruence property of
  the filtration (`minimalCongruentCongruence`, KP Proposition B.10.10), so its Lie
  lattice is `t(K)_{r+1}` (KP Corollary 2.10.11).

Since the depth `r` ranges over `ℝ≥0`, the Lie congruence holds at all nonnegative
real depths.

As in the statement, the file makes the tower instance `GenericLie.instIsScalarTower`
a local instance of high priority, so that the lattice condition elaborates with the
same instances as in `TorusFiltration.MoyPrasadStatements` and `TorusFiltration.Lie`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`
(PDF page = printed page + 31):

- Propositions B.10.15 and B.10.16, printed pp. 693–694, where `t(k)_r` is the Lie
  algebra of `T_r^mc` and the proof of B.10.15 applies Lemma A.5.13(4) to `T_r^mc`;
- Lemma A.5.13(4), printed pp. 636–637: `Lie(G_n) = Lie(G) ⊗ 𝔪^n` for the `n`th
  congruence group scheme `G_n` of `G`;
- Proposition B.10.10, printed p. 690, the congruence property of the minimal
  congruent filtration.
