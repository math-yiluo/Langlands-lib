# The regular character of a discrete series from Harish-Chandra's regularity theorem

`Langlands.RealReductive.DiscreteSeriesRegularCharacterReductionStatement`
asserts, for every linear real reductive group `R` on `G` with a Borel
measurable structure on `⁰G`, that
`Langlands.Archimedean.HarishChandraRegularCharacterStatement` implies
`DiscreteSeriesRegularCharacterStatement R`. This file states the implication
and does not prove it.

The hypothesis is Harish-Chandra's regularity theorem in the form of the module
`Langlands.Representation.Archimedean.HarishChandraRegularCharacter`: for a real
Lie group of the Harish-Chandra class (`IsHarishChandraClass`), a maximal compact
subgroup `K`, a Haar measure and an irreducible unitary representation admissible
for `K`, the character is given by a function that is continuous on the regular
set in the sense of Harish-Chandra (`IsHarishChandraRegular`), takes the central
scalar of the representation out of central translates, and represents the trace
of the integrated operator of every smooth compactly supported test function. Its
universe parameters are instantiated at the universe of `𝔸` for the model space
and the model vector space, the universe of `G` for the group, and the universe of
the Hilbert spaces of the representations of `G`. These are the universes of the
Lie algebra of `⁰G`, a subalgebra of `𝔸`, of `⁰G`, a subgroup of `G`, and of the
Hilbert space of a representation of `G` restricted to `⁰G`.

The conclusion is the statement of the module
`Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterStatement`:
for `R` of inner type, a Haar measure `μ` on `⁰G`, and an irreducible discrete
series `π` of `G` modulo `A_G` with `A_G`-character `χ⁻¹` and central character
`ω`, there is a function `Θ` on `⁰G` with
`IsRegularCharacterFunction π χ μ Θ` (continuity on the regular set of `G` in the
sense of the Weyl discriminant, integrability against every test function of
`TestFunction R χ`, and the trace identity over `⁰G`) and
`Θ(zg) = ω(z) Θ(g)` for `z` in the centre of `G` lying in `⁰G`.

## Mathematical content

The implication applies the regularity theorem to `⁰G`, with the real reductive
structure `R.zeroReductive hR` and its exponential charts, its maximal compact
subgroup and the restriction of `π` to `⁰G`. It needs the following facts about a
group `G` of inner type.

- `⁰G` is a Lie group of the Harish-Chandra class: its Lie algebra is reductive,
  it has finitely many connected components, its adjoint action on the
  complexified Lie algebra is by inner automorphisms, and the commutator subgroup
  of its identity component has finite centre.
- An element of `⁰G` that is regular for the Weyl discriminant of `G` is regular
  in the sense of Harish-Chandra in `⁰G`.
- The restriction of `π` to `⁰G` is irreducible and unitary, hence admissible for
  the maximal compact subgroup.
- A test function of `TestFunction R χ` restricts to a smooth compactly supported
  function on `⁰G`, and the integrated operator over `⁰G` that enters the trace
  identity of `IsRegularCharacterFunction` is the integrated operator of the
  restriction of `π`.

The central covariance on `C(G) ∩ ⁰G` is the second clause of the regularity
theorem, since an element of the centre of `G` lying in `⁰G` is central in `⁰G`
and acts in `π` by the scalar `ω(z)`.

## Sources

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
  Examples* (1986), Theorem 10.36, printed p. 372: every invariant
  eigendistribution on `G` is given on all of `G` by a locally integrable function
  whose restriction to the regular set is real analytic. The Markdown page of
  `HarishChandraRegularCharacterStatement` cites the parts of Knapp's Chapter X
  that give the form of the theorem used as the hypothesis.
  `knapp-1986-representation-theory-semisimple-groups`, SHA-256
  `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
- N. R. Wallach, *Real Reductive Groups I* (1988), §2.2.2, printed p. 48, defines
  `⁰G` and gives its direct product with the split component on the subgroup
  acting trivially on the centre of the Lie algebra; the implication passes from
  `G` to `⁰G` through this product. `wallach-1988-real-reductive-groups-i`,
  SHA-256 `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
