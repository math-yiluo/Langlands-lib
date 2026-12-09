# Central and infinitesimal characters of irreducible admissible representations

`Langlands.RealReductive.IrreducibleAdmissibleCharactersStatement` states S2.4
of the [real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).
For any linear `RealReductiveGroup 𝔸 G` and any topologically irreducible,
admissible Fréchet representation `π`, a continuous homomorphism
`χ : Subgroup.center G →* ℂˣ` acts on the entire carrier by the formula in
`HasCentralCharacter R π.linearRepresentation χ`.

The infinitesimal assertions use any compact and Lie algebra actions on
`harishChandraSpace R π` satisfying `IsHarishChandraModuleOf R π ρ dπ`. Under
`R.IsInnerType` the Lie action satisfies `Langlands.Archimedean.HasInfinitesimalCharacter`,
so every element of the centre of `U(𝔤_ℂ)` acts by a scalar. For general
`R`, the same scalar conclusion is stated for the central elements fixed by
`R.envelopingAdjoint g` for every `g : G`.

Borel–Wallach gives the character assertions for irreducible admissible
modules in its connected-type setting. Its group-centre comparison in
0.2.7 concerns the compact-centre case. In the formulation here, the
entire group centre acts on the original representation. A central
group element commutes with both actions on the Harish-Chandra module.
For an enveloping-algebra element, centrality gives commutation with
the Lie action and `Ad(G)`-invariance gives commutation with the compact
action. Dixmier's lemma on the countable-dimensional irreducible module
is the scalar argument for both. In inner type all central elements of
the enveloping algebra are `Ad(G)`-invariant.

## Sources

- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed. (2000), 0.2.5 and 0.2.7,
  printed p. 4, for the scalar character actions. Source ID
  `borel-wallach-2000-continuous-cohomology-2nd-ed`, PDF SHA-256
  `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
- N. R. Wallach, *Real Reductive Groups I* (1988), 0.5.2–0.5.3, printed
  p. 11, and 3.4.1, printed p. 82, for Dixmier's lemma, the extension
  of the Lie action to the enveloping algebra, and the invariant centre
  in inner type. Source ID `wallach-1988-real-reductive-groups-i`, PDF SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
