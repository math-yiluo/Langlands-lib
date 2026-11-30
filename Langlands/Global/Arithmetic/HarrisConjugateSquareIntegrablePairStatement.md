# The square-integrable conjugate pair of a conjugate self-dual cuspidal class

The module `Langlands.Global.Arithmetic.HarrisConjugateSquareIntegrablePairStatement`
defines two propositions in the namespace `Langlands.Global.Harris`. It states them and
proves neither. They are inputs of Clozel's global Jacquet–Langlands transfer from
`GL_n` over a CM field to the unit group `Dˣ` of a division algebra `D` over that field,
divided at a conjugate pair of places `v`, `v̄` (Clozel 1991, Théorème 3.3(i)): the
binders of `Langlands.Shimura.HarrisClozel.HarrisClozelSupercuspidalGlobalJLStatement`
(module `Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLStatement`) on the
source representation, for a source given as a conjugate self-dual cuspidal class. The
target of that statement is the unit group of the algebra; the later descent from `Dˣ`
to the unitary group `U` of `D` with its involution (Clozel 1991, Proposition 4.11) is a
separate step and is not involved here.

## The square-integrable conjugate pair

`ConjugateSelfDualSquareIntegrablePairStatement.{u, uV}` quantifies over a CM field
`E : Type u` (a number field with `IsCMField E` and compact adelic quotient
`AdeleQuotient E`), a natural number `r`, a cuspidal class
`c : CuspidalOperatorRealization.IsoClass E r` of `GL_{r+1}` over `E`, and a finite
place `v` of `E`. If `c` is conjugate self-dual (`c.IsConjugateSelfDual`) and has a
supercuspidal component at `v` (`c.HasSupercuspidalComponent.{u, uV} v`: some spectral
presentation, with factors in the universe `uV`, of some representative is supercuspidal
at `v`), then there are a representative `S` of `c` (`S.isoClass = c`) and a spectral
presentation `P : CuspidalSpectralPresentation.{u, u} S`, with factors in the universe of
`E`, such that

1. every local component `P.localComponent p`, `p` a finite place of `E`, is
   irreducible and admissible;
2. the components at `v` and at the complex conjugate place `v̄ = conjPlace E v` are
   supercuspidal (`LocalRealization.IsSupercuspidal`);
3. the components at `v` and at `v̄` are square-integrable modulo the centre
   (`LocalRealization.IsSquareIntegrable`).

At `E : Type` (`u = 0`) these are, for this `S` and this `P`, the hypotheses of
`HarrisClozelSupercuspidalGlobalJLStatement` on the local components of the source:
irreducible and admissible everywhere, square-integrable and supercuspidal at `v` and
at `v̄`.

### How it follows from results stated in the Library

- `conjugateSelfDualSupercuspidalConjPlace` (it proves
  `ConjugateSelfDualSupercuspidalConjPlaceStatement`) gives a supercuspidal component
  of `c` at `v̄`, from the one at `v` and conjugate self-duality.
- `cuspidalAllLocalIrreduciblePresentationExistence` gives, for a representative `S`
  of `c`, a presentation `P` with factors in the universe of `E` whose local components
  are all irreducible and admissible.
- `CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff` puts the
  supercuspidal components at `v` and `v̄` on presentations of `S` itself; a
  supercuspidal component is irreducible, so
  `CuspidalSpectralPresentation.localComponent_isoClass_eq` and
  `LocalRealization.IsSupercuspidal.of_isoClass_eq` make `P` supercuspidal at `v` and
  at `v̄`.
- `conjugateSelfDualUnitaryCentralCharacter` gives `S` a unitary central character;
  then `S.realization` is unitarizable and so are the local components of `P`
  (`CuspidalSpectralPresentation.localComponent_isUnitarizable`, module
  `Langlands.Global.Arithmetic.HarrisFiniteCharacterCorrectionProof`), and
  `LocalRealization.isSquareIntegrable_of_isSupercuspidal` (same module) makes a
  unitarizable supercuspidal component square-integrable modulo the centre.

## Triviality on the split centre

`ConjugateSelfDualSplitCentreStatement.{u}`: for a CM field `E : Type u` as above and a
cuspidal realization `S : CuspidalOperatorRealization E r` with conjugate self-dual class,
`CuspidalPairPoles.IsTrivialOnSplitCentre S` holds: every function in the realization is
invariant under left translation by the scalar matrices `a · 1`, `a` an idele whose
finite part is `1` and whose components at all archimedean places are one and the same
positive real number `t` (`IsPositiveArchimedeanScalar`). This group `ℝ_{>0}` is
`A_(GL_{r+1})`, the identity component of the real points of the maximal `ℚ`-split torus
in the centre of `Res_{E/ℚ} GL_{r+1}`.

`HarrisClozelSupercuspidalGlobalJLStatement` assumes this positive-diagonal condition on
its `GL_{r+1}` source, because its target is the `L²` space of the unit group of the
algebra on the quotient by the same positive diagonal scalars. Clozel uses the
analogous quotient for his similitude group `G`: in §5.2 (printed p. 134) the
representations considered occur in `L²(G(ℚ) A_G \ G(𝔸))` with `A_G` the identity
component of the split part of the centre of `G(ℝ)`, and after (5.13) (printed p. 136)
this group is identified as `S(ℝ)⁺` for the maximal central split torus `S` of `G`. The
Lean predicate concerns `GL_{r+1}` over `E`, not the similitude group. The condition
holds for the following reason. The
central character `ω` of `S` satisfies `ω ∘ σ = ω^{−1}` for the complex conjugation `σ`
of `E`, since `S` is conjugate self-dual (the proof of
`conjugateSelfDualUnitaryCentralCharacter`, module
`Langlands.Global.Arithmetic.HarrisConjugateSelfDualUnitaryCentralCharacterProof`, derives
this relation first on the ideles with archimedean part `1`, then by density on the
whole idele class group, and deduces from it the unitarity of `ω`). The positive archimedean scalars are fixed by `σ`, so `ω² = 1` on them; they
form a connected group, on which a continuous character with values in `{±1}` is
trivial. A realization with central character trivial on these scalars is invariant
under them.

## Sources

- Harris, *The local Langlands conjecture for GL(n) over a p-adic field, n < p*, Invent.
  Math. 134 (1998). Theorem 1.2(i)–(ii) (printed p. 185) has the square-integrable and
  conjugate self-dual hypotheses on the cuspidal representation of `GL_n` over the CM
  field (the class `CU(n, E)` includes conjugate self-duality). Proposition 4.8 and its
  proof (§4, printed pp. 201–203) provide a conjugate self-dual cuspidal weak automorphic
  induction `Π` on `GL_n` with a supercuspidal component at the distinguished auxiliary
  place `v(*)₁`; this is the kind of source the first statement takes.
- Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991). Théorème 3.3(i) (§3.1, printed
  p. 108) transfers a cuspidal representation of `GL_n` that is square-integrable at the
  places where the algebra is divided to an automorphic representation of `Dˣ` with
  local Jacquet–Langlands matching. Théorème 5.7 (§5.3, printed p. 142) is the CM
  setting with discrete series components in which the transfer is used. §5.2 (printed
  p. 134, and p. 136 after (5.13)) is the source of the similitude spectrum
  `L²(G(ℚ) A_G \ G(𝔸))` with `A_G = S(ℝ)⁺` discussed above.

The statements here are derived: their content is the specialisation of those
hypotheses to a conjugate self-dual source with a supercuspidal component, with the
Library's notions of presentation and local component.
