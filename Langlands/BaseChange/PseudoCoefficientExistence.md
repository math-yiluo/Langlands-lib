# Existence of pseudo-coefficients of square-integrable representations of `GL_n(F)`

The module `Langlands.BaseChange.PseudoCoefficientExistence` proves

```lean
theorem pseudoCoefficientExistence : PseudoCoefficientExistenceStatement.{u, uV}
```

with the field universe `u` and the carrier universe `uV` free and no hypothesis added.

## The statement

`Langlands.BaseChange.PseudoCoefficientExistenceStatement` (module
`Langlands.BaseChange.PseudoCoefficientExistenceStatement`) is Kazhdan (1986), Theorem K(a),
in the fixed central character form of Henniart–Lemaire (2011), II.5.13, Proposition, for
`E = F` and `σ = 1`. Let `F` be a nonarchimedean local field of characteristic zero, give
`GL_n(F)` its Borel σ-algebra, and let `π` be an irreducible admissible representation of
`GL_n(F)` on a complex vector space that is square-integrable
(`JacquetLanglands.IsSquareIntegrable`), with central character `χ`. Then for every Haar measure
`μ` on `GL_n(F)` there is `f ∈ C^∞_c(GL_n(F))` (`SchwartzBruhat`) with
`IsPseudoCoefficient μ χ π hπ f`: the distribution character of `π` takes the value `1` at `f`,
and the distribution character of every irreducible admissible tempered representation with
central character `χ` that is not isomorphic to `π` takes the value `0` at `f`. The function `f`
is compactly supported on `GL_n(F)`, not only modulo the centre; the statement's Markdown
compares it with the sources.

## Proof

The proof applies two theorems of the Library.

1. `twistedPseudoCoefficientExistence` (module
   `Langlands.BaseChange.TwistedPseudoCoefficientExistenceProof`) proves
   `TwistedPseudoCoefficientExistenceStatement.{u, v, uW}` for all universes; it is used at
   `.{u, u, uV}`, so that the extension field `E` lives in the same universe as `F`. This is
   the existence of twisted pseudo-coefficients of Henniart–Lemaire (2011), II.5.13, and
   Arthur–Clozel (1989), Chapter 1, Corollary 2.10, for every cyclic `F`-algebra `E` that is a
   field, including `E = F` with `σ = 1` and `l = 1`.
2. `pseudoCoefficientExistenceOfTwisted` (module
   `Langlands.BaseChange.PseudoCoefficientExistenceOfTwisted`) proves
   `PseudoCoefficientExistenceOfTwistedStatement.{u, uV}`, the implication
   `TwistedPseudoCoefficientExistenceStatement.{u, u, uV} → PseudoCoefficientExistenceStatement.{u, uV}`.
   It specializes the twisted statement to `E = F`, `σ = 1`, `l = 1` with the identity
   intertwiner, where the twisted and the ordinary trace tests agree, and it shows that a
   square-integrable `π` is a σ-discrete series for `σ = 1` by the non-induction theorem
   `squareIntegrableNotInduced` (module `Langlands.BaseChange.SquareIntegrableNotInduced`)
   together with the temperedness of square-integrable representations.

The theorem is the application of the implication in step 2 to the theorem of step 1; the
function `f` is the twisted pseudo-coefficient of `(π, id)` for `μ`, without change.

## Sources

- D. Kazhdan, "Cuspidal geometry of p-adic groups", J. Analyse Math. 47 (1986), Theorem K(a)
  (printed p. 7).
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.5.13, Définition and Proposition
  (printed pp. 113–114).
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula* (1989), Chapter 1, Corollary 2.10 (printed p. 18).
