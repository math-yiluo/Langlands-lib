# Finite length of complex standard modules

Lean module: `Langlands.Representation.Archimedean.ComplexStandardFiniteLength`.

The module states one proposition, `Langlands.Archimedean.ComplexStandardFiniteLengthStatement`,
and proves nothing. It imports `Langlands.Representation.Archimedean.GKCompositionSeries` and
`Langlands.Representation.Archimedean.PrincipalSeriesGKModule`.

## Library names used

* `ComplexCharacterData` (namespace `Langlands.LocalFactor.Archimedean`): a character
  `z ↦ (z/‖z‖)^l ‖z‖^{2t}` of `ℂˣ`, with weight `l : ℤ` and exponent `t : ℂ`.
* `complexStandardModule n ds` (module `StandardModule`): the principal series of `GL_n(ℂ)`
  given by the characters of the list `ds`, placed along the diagonal. It is normalized
  induction from the upper triangular Borel subgroup, and `GL_n(ℂ)` acts by right translation.
  A position past the end of `ds` gets the trivial character.
* `complexStandardRep n ds` and `complexStandardLie n ds` (module `PrincipalSeriesGKModule`).
  They act on `kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)`, the
  `U(n)`-finite functions of that principal series. The first is right translation by `U(n)`.
  The second is the right-derivative action of the complexified Lie algebra `ℂ ⊗_ℝ 𝔤𝔩_n(ℂ)`.
  Together they make the `(𝔤𝔩_n(ℂ), U(n))`-module of the standard module
  (`isComplexGKModule_complexStandardModule`).
* `GKStableSubspaces ρ π` (module `GKCompositionSeries`): the complex subspaces stable under
  both the compact action `ρ` and the Lie action `π`. It is a bounded modular lattice ordered
  by inclusion, with intersection as meet and sum as join.

## Statement

`ComplexStandardFiniteLengthStatement`: for every `n : ℕ` and every
`ds : List ComplexCharacterData` with `ds.length = n`, let
`S = GKStableSubspaces (complexStandardRep n ds) (complexStandardLie n ds)`. Then

* `WellFoundedLT S`: the strict inclusion `<` is well founded, so there is no infinite
  strictly decreasing sequence of stable subspaces (the descending chain condition), and
* `WellFoundedGT S`: the reverse strict inclusion `>` is well founded, so there is no
  infinite strictly increasing sequence of stable subspaces (the ascending chain condition).

The hypothesis `ds.length = n` says that `ds` has exactly one character for each diagonal
position of `GL_n(ℂ)`, which is the convention for standard modules.

**Meaning.** The stable subspaces are the `(𝔤, K)`-submodules of the Harish-Chandra module of
the standard module, for `K = U(n)`. The two chain conditions together say that this module has
finite length. In a modular lattice, both chain conditions hold exactly when the lattice has a
finite maximal chain from `⊥` to `⊤`. Then all such chains have the same length by
Jordan–Hölder. The theorem `gkCompositionSeries : GKCompositionSeriesStatement ρ π` of the
module `GKCompositionSeries` turns the two conclusions into a finite composition series
`s : CompositionSeries S` with `s.head = W` and `s.last = N` for any stable `W ≤ N`. In
particular there is one from `⊥` to `⊤`.

## Sources

* A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986 (`knapp-1986-representation-theory-semisimple-groups`; in
  its scanned PDF the page number is the printed page plus 14). Section X.9 (printed pp. 374–375) defines a Harish-Chandra module: a finitely
  generated admissible representation, where finitely generated means that finitely many
  `K`-finite vectors generate all `K`-finite vectors under `U(𝔤^ℂ)`. Corollary 10.42 (printed
  p. 376) states that every Harish-Chandra module has a finite composition series. It also
  states that the multiplicities of the irreducible subquotients do not depend on the
  composition series. This is Harish-Chandra's finite-length theorem. Knapp works with
  representations on Hilbert spaces, and his composition series consists of closed invariant
  subspaces. The Lean statement is the corresponding assertion for the algebraic module of
  `U(n)`-finite functions. Chapter X introduces global characters for linear connected
  reductive groups (printed p. 333), and some of its sections add hypotheses such as
  semisimplicity. The corollary is therefore cited here as the general theorem, not as a
  statement verified line by line for `GL_n(ℂ)`.
* A. I. Badulescu and D. Renard, *Unitary dual of GL(n) at archimedean places and global
  Jacquet–Langlands correspondence*, Compositio Math. 146 (2010), 1115–1164
  (`badulescu-renard-2010-unitary-dual`). Section 2 (printed pp. 1123–1124) works in the
  category of Harish-Chandra modules for `K = U(n)` when the group is `GL(n, ℂ)`. It defines
  the products `π₁ × π₂` for finite-length representations. Theorem 3.3 (i)
  (printed pp. 1124–1125) says that the standard representation `λ(d) = d₁ × ⋯ × d_l` has a
  unique irreducible quotient, and that this quotient appears with multiplicity one in a
  Jordan–Hölder sequence of `λ(d)`. For `GL(n, ℂ)` the essentially square-integrable `dᵢ` are
  characters of `ℂˣ`, so `λ(d)` is a principal series. The theorem therefore uses that it has
  finite length. Badulescu–Renard order the characters in a standard order (weakly
  decreasing real exponents). The Lean statement makes no assumption on the order of `ds`.
  Knapp's corollary concerns every Harish-Chandra module and has no such restriction.

The Lean statement is the finite length of these Harish-Chandra modules, written as the two
chain conditions on the lattice of stable subspaces. A finite composition series bounds the
length of every strict chain, by the Jordan–Hölder theorem for modular lattices. So it gives
both chain conditions, and conversely the two chain conditions give a finite composition series
by `gkCompositionSeries`. The statement does not say how often a given irreducible module occurs
as a subquotient.

## Related Library results

* `Langlands.Archimedean.RealStandardFiniteLength.realStandardFiniteLength :
  RealStandardFiniteLengthStatement` (module `RealStandardFiniteLength`) proves the two chain
  conditions for real standard modules at the rank of their block list. That statement uses
  the subtype `StableSubspaces n ds` of the same form for `realStandardRep` and
  `realStandardLie`.
* `Langlands.Archimedean.complexStandardAdmissible` (module
  `Langlands.Automorphic.ArchimedeanStandardAdmissibleProof`) proves that complex standard
  modules are admissible.
* `Langlands.Archimedean.exists_isIrreducibleGKModule_quotient` (module
  `GKModuleIndependentFamilyFinite`): a nonzero vector of a stable subspace generates a stable
  subspace `N` with a stable subspace `S ⊆ N` such that `N / S` is an irreducible
  `(𝔤, K)`-module. It is one possible ingredient of a proof.
