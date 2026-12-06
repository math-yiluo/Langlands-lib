# Uniqueness in the Jacquet–Langlands relation

Let `F` be a nonarchimedean local field of characteristic zero and `D` a
finite-dimensional central division algebra over `F` with its module topology.

## Division-algebra side

- `trace_eq_of_forall_isRegular`: two finite-dimensional smooth representations
  of `Dˣ` whose traces agree at the regular units have the same trace
  everywhere: near any `x` both representations are constant
  (`isOpen_setOf_eq_one`) and the neighbourhood contains a regular unit
  (`exists_isRegular_mem`).
- `nonempty_iso_of_regular_character`: assuming
  `IrreducibleDivisionUnitsFiniteDimensional F D`, two irreducible admissible
  representations of `Dˣ` (in the same carrier universe) whose characters have a
  common value at every regular unit are isomorphic. The characters are the
  traces (`hasCharacterValue_trace`), equal everywhere, so the distribution
  characters are equal (`eq_of_hasLocalValue_of_support`); the Library's
  `Langlands.Character.finiteFamilyLinearIndependence` (Bernstein–Zelevinsky
  1976, Proposition 2.19) excludes equal characters of inequivalent irreducible
  admissible representations.
- `IsJacquetLanglandsSmoothPair.nonempty_iso_right`: two representations of `Dˣ`
  related to the same representation of `GL_n(F)` are isomorphic (conjunct 3 of
  `IsJacquetLanglandsBijection`). Every regular unit corresponds to some
  element of `GL_n(F)` (`exists_corresponds`), where both pairs fix the same
  value.

## General linear side

- `nonempty_iso_of_elliptic_character`: given the Library's
  `Langlands.BaseChange.EllipticDiscreteTraceSeparationStatement` and `0 < n`,
  two irreducible essentially square-integrable representations of `GL_n(F)`
  whose characters have a common value at every regular elliptic element are
  isomorphic: their distribution characters agree on regular elliptic tests
  (`eq_of_hasLocalValue_of_support`), and the separation statement with a
  one-member family gives an equivalence.
- `IsJacquetLanglandsSmoothPair.nonempty_iso_left`: two representations of
  `GL_n(F)` related to the same representation of `Dˣ` are isomorphic
  (conjunct 4), given that every regular elliptic element of `GL_n(F)`
  corresponds to a unit of `D` and the separation statement.

These are the injectivity parts of the bijection of Deligne–Kazhdan–Vignéras
(in Bernstein–Deligne–Kazhdan–Vignéras 1984), Théorème principal, printed p. 34,
and §B.1.g, printed p. 81.
