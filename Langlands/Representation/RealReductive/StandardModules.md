# Standard modules

`standardModule P σ ν` is the normalized Hilbert induction of an irreducible
tempered representation `σ` of the zero Levi `M`, with exponent `ν`. Its chamber
condition compares the real part of `ν` with zero on the trace dual of every
positive root of the parabolic. The weak inequalities include the chamber
walls. This defines the standard module of D9.1. The open chamber condition
used to attach a Langlands quotient appears in `IsLanglandsData`.

The definition in `Langlands.RealReductive` uses Hilbert induction for linear
real reductive groups. The `standardModule` in
`Langlands.Representation.Classification.LanglandsData` uses smooth parabolic
induction for non-archimedean groups.

Langlands bases the standard objects on parabolic induction from tempered
data. Knapp, *Representation Theory of Semisimple Groups* (1986), §VIII.15,
printed pp. 266–267, gives the open-chamber classification. Vogan,
*Representations of Real Reductive Lie Groups* (1981), Definitions 6.6.1–6.6.4,
printed pp. 409–413, and Clozel–Delorme, *Le théorème de Paley–Wiener invariant
pour les groupes de Lie réductifs. II* (1990), introduction, printed p. 194,
provide the standard induced representations used in character expansions.
