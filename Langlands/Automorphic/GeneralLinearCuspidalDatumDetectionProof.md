# Cuspidal data detect the noncuspidal spectrum of `GL_n`

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionProof` works in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It proves

`generalLinearCuspidalDatumDetection : GeneralLinearCuspidalDatumDetectionStatement`.

A closing `example` checks that the theorem has exactly the type of the statement.

## Statement

The proposition is stated in the module
`Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionStatement`, whose page states it
precisely and relates it to the literature. Let `F` be a number field, `r : ℕ`, and `y` a vector
of canonical `L²([GL_{r+1}])`, the space `L²` of `GL_{r+1}(F) \ GL_{r+1}(𝔸)` modulo the positive
split centre. Suppose that `y` is orthogonal to the packet space `cuspidalDatumPacketSpace F r d hd S`
of every datum with `k > 1` blocks of sizes `d j + 1` (`hd : ∑ j, (d j + 1) = r + 1`), where each
`S j` is a cuspidal realization of `GL_{d j + 1}` trivial on the positive split centre of its
block. Then `y` lies in the cuspidal subspace `canonicalFullAEL2CuspidalSubmodule`: its constant
terms along all proper parabolic subgroups vanish almost everywhere.

This is a consequence of the decomposition of `L²` along cuspidal data of Langlands, in the form
of J. Arthur, *Eisenstein series and the trace formula*, Corvallis 1977, Part 1, Proc. Sympos.
Pure Math. 33 (1979), Lemma 6, pp. 256–257: a vector orthogonal to the spaces `L²_χ` of all
cuspidal data `χ` attached to proper parabolic subgroups is a cusp form. The proof below follows
the density argument of Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series*,
II.1.12 (with Remark 2 of I.3.4), restricted to the standard block parabolics of `GL_{r+1}`.

## Proof

The proof is the term

`generalLinearCuspidalDatumDetection_of_constantTerm generalLinearStandardBlockL2Cuspidality
  generalLinearCuspidalDatumConstantTerm`.

It combines three results of the Library.

- `generalLinearCuspidalDatumDetection_of_constantTerm`, in the module
  `Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionReduction`, proves the target from
  `GeneralLinearStandardBlockL2CuspidalityStatement` and
  `GeneralLinearCuspidalDatumConstantTermStatement`. By the first, it suffices to prove
  `HasVanishingStandardBlockL2ConstantTerm F r y B` for every ordered block shape `B` of `r + 1`:
  for every proper rational parabolic of `GL_{r+1}` whose subgroup functor is the block parabolic
  of `B`, the constant term of `y` along it vanishes Haar-almost everywhere on the norm-one adelic
  group. This is shown by strong induction on the number of non-cuts of `B`. Fix `B` and a
  proper rational parabolic `P` matching its block parabolic. Then `B` has at least two blocks,
  since a shape with at most one block has the whole group as its block parabolic, which is not
  a proper parabolic; for such a shape the predicate holds vacuously. A strict refinement of `B`
  has more cuts, so the induction hypothesis gives the predicate for all strict refinements. The
  shape `B` is the shape `cuspidalDatumShape` of its block sizes, and as it has at least two
  blocks, the orthogonality hypothesis of the target covers the packet spaces needed by the
  second statement, which gives the vanishing of the constant term along `P`.
- `generalLinearStandardBlockL2Cuspidality`, in the module
  `Langlands.Automorphic.GeneralLinearStandardBlockL2CuspidalityProof`, proves
  `GeneralLinearStandardBlockL2CuspidalityStatement`: if
  `HasVanishingStandardBlockL2ConstantTerm F r y B` holds for every ordered block shape `B`, that
  is, the constant terms of `y` along the proper rational parabolics matching the standard block
  parabolics vanish almost everywhere, then `y` is cuspidal. Every proper rational parabolic of
  `GL_{r+1}` is a rational conjugate of a proper standard block parabolic, and conjugation moves
  the constant term by a left translation, which preserves almost-everywhere vanishing.
- `generalLinearCuspidalDatumConstantTerm`, in the module
  `Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermProof`, proves
  `GeneralLinearCuspidalDatumConstantTermStatement`: if
  `HasVanishingStandardBlockL2ConstantTerm F r y B'` holds for the strict refinements `B'` of a
  block shape and `y` is orthogonal to the packet spaces of the cuspidal data of that shape, then
  the predicate holds for the shape itself: the constant term of `y` along every proper rational
  parabolic matching its block parabolic vanishes almost everywhere (vacuously for a one-block
  shape). Its proof unfolds the pairing of `y` with the pseudo-Eisenstein packets to an integral
  of the constant term against the sections and profiles of the data, and detects the constant
  term by these unfolded integrals.

The axioms used are `propext`, `Classical.choice` and `Quot.sound`.
