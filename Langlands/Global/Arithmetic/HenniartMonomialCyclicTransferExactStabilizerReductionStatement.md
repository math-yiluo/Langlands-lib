# The spaced monomial cyclic transfer from Proposition 4.8, Arthur–Clozel III.4.2(a) and uniqueness

This module states one implication and proves nothing.

`Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerReductionStatement.{uK, uW, uP}`
is the proposition

```lean
Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uK, uP} →
Langlands.Automorphic.Unramified.CyclicPrimeIsobaricLiftStatement.{0, 0, uP, uP} →
Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedRepresentationUniquenessStatement.{0, uW, uW, uP, uP} →
HenniartMonomialCyclicTransferExactStabilizerStatement.{uK, uW, uP}
```

Its conclusion is the cyclic transfer of monomial associations for Hecke characters that
carry the spaced exact-stabilizer datum of Harris 1998, Proposition 4.8
(`HenniartMonomialCyclicTransferExactStabilizerStatement`, module
`HenniartMonomialCyclicTransferExactStabilizerStatement`), at the same levels `uK, uW, uP`.

## The three premises

1. `Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement` (module
   `HarrisProposition48AuxiliaryExactStabilizerSpacedStatement`): Harris 1998,
   Proposition 4.8, for the problems of its induction that satisfy the hypotheses at the
   auxiliary place only, with Harris's condition (4.12) on the auxiliary character, even real
   degree and weights at distance at least two. Its conclusion `HasSolution` gives a cuspidal
   class over the base field that is a weak automorphic induction of the inducing character.
2. `Langlands.Automorphic.Unramified.CyclicPrimeIsobaricLiftStatement` (module
   `IsobaricCyclicTransferStatement`): Arthur–Clozel 1989, Chapter III, Theorem 4.2(a). For
   `E/F` cyclic of prime degree, a character `η` of `F` with norm kernel `E`, and a cuspidal
   `π` with unitary central character that is not isomorphic to `π ⊗ (η ∘ det)`, `π` has
   exactly one weak base change to `E` among the unitary isobaric data, and it is cuspidal.
3. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedRepresentationUniquenessStatement`
   (module `AssociatedUniquenessStatement`): Henniart 2000, §2.2, uniqueness of the Weil
   side. Two semisimple representations of a relative Weil group `W_{E/F}` that are weakly
   associated with the same cuspidal class are equivalent.

No other premise is assumed.

## How the premises enter

The statement concerns a prime cyclic step `E/F`, a Hecke character `ξ` of `D` with the
spaced exact-stabilizer datum for `F ⊆ D ⊆ Lg`, and a cuspidal class `π` over `F` that is a
weak automorphic induction of `ξ`. The relative Weil group `W_{L/E}` is a normal subgroup of
prime index of `W_{L/F}`. The intended argument distinguishes whether `E` lies in `D` inside
`L`.

- If `E` lies in `D`, the restriction of `Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` to `W_{L/E}` is the
  direct sum of `[E : F]` Mackey constituents. Each is the reciprocity induction of a
  character of a Mackey child of Harris's induction over `E`. Premise 1 gives each child a
  cuspidal class weakly induced from its character, as in Harris's proof (pp. 201–203).
- If `E` does not lie in `D`, the restriction is irreducible. Let `η` be a character of `F`
  with norm kernel `E`. If `π` were isomorphic to `π ⊗ (η ∘ det)`, the representation
  `Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` and its twist by `η ∘ τ_F` would both be weakly
  associated with `π`. Premise 3 would make them equivalent. Since `η ∘ τ_F` is trivial on
  `W_{L/E}` but not on `W_{L/F}`, an intertwiner would then commute with `W_{L/E}` without
  being scalar, which contradicts irreducibility. Premise 2 then gives the cuspidal weak base
  change of `π`.

## Universe levels

The conclusion is at the levels `uK` (the `p`-adic field `K`), `uW` (the carriers of the Weil
representations `A i`) and `uP` (the local factors of the spectral presentations of the
automorphic side), as in the target statement. The premises are taken at the following
levels.

- Premise 1 at `{uK, uP}`. The problems of Harris's induction built from the datum have the
  `p`-adic field `K : PadicField.{uK} p` of the datum or its finite extensions in the same
  universe, so `Proposition48Problem.{uK}`. The level `uP` makes the weak automorphic
  inductions in `HasSolution.{uK, uP}` the relation `IsWeakAutomorphicInductionOf.{0, 0, uP}`
  of the hypothesis on `π` in the target, which `weakInductionAssociation` turns into weak
  association at the level `uP` of the conclusion.
- Premise 2 at `{0, 0, uP, uP}`. The number fields lie in `Type`, and the weak base change
  it provides is `IsobaricData.IsWeakBaseChangeOf.{0, 0, uP, uP}`, the relation of the
  conclusion.
- Premise 3 at `{0, uW, uW, uP, uP}`. It compares `Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` and its
  twist by `η ∘ τ_F`, both on carriers in `uW`, each weakly associated with `π` at the level
  `uP`.

## Sources

- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
  Invent. Math. 134 (1998): Proposition 4.8, printed p. 201; its proof, pp. 201–203;
  condition (4.12) in the proof of Lemma 4.7, p. 204. Registered `harris-1998-local-langlands`,
  SHA-256 `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
  [Registered original](../../../notes/henniart/sources.md#ha98)
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula* (1989): Chapter III, Definition 4.1 and Theorem 4.2, pp. 202–203.
  Registered `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
  [Cyclic transfer formulation](../../Automorphic/Unramified/IsobaricCyclicTransferStatement.md)
- G. Henniart, *Une preuve simple des conjectures de Langlands pour `GL(n)` sur un corps
  `p`-adique*, Invent. Math. 139 (2000): §2.2, pp. 443–444, and §3.4, p. 449. Registered
  `henniart-2000-simple-proof`, SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
  [Registered original](../../../notes/henniart/sources.md#h00)

The statement is an implication between statements of these sources assembled for the
Library's route to Henniart's globalization; it is not a statement of the papers.
