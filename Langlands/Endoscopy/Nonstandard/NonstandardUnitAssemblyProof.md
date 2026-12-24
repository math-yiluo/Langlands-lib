# Assembling the nonstandard unit identity

`Langlands.Endoscopy.Nonstandard.nonstandardUnitAssembly` proves
`NonstandardUnitAssemblyStatement`: if `NonstandardUnitSumsStatement`,
`TripleMatchedFamiliesStatement` and `StableFamilyConvergesStatement` hold,
then `NonstandardUnitStatement` holds. This is the last step of Waldspurger,
*L'endoscopie tordue n'est pas si tordue*, §4.10: the unit identity for the
hyperspecial Lie lattice indicators is first obtained as an identity of
stable sums, and the existence of matched families and convergence of the
orbital integrals give the full identity.

Proof. Given the rank bound `n`, `NonstandardUnitSumsStatement` gives a bound
`N` on the residue characteristic, and the proof keeps the same `N`. Fix a
triple `T` with positive `p`-unit scales, reductive integral models `M₁` and
`M₂`, ambient Haar measures `dg` and `dh` giving the integral points mass one,
and tests `f` and `h` equal to the indicators of the two hyperspecial Lie
lattices. Under these hypotheses `NonstandardUnitSumsStatement` gives
`T.toLeviTriple.SumsMatch dg dh f h`. Unfolding `LeviTriple.Matches` at a
regular point `X` whose stable classes on both sides are nonempty:

- `TripleMatchedFamiliesStatement` gives matched families `D` and `E`;
- for any matched families `D` and `E`, `StableFamilyConvergesStatement` gives
  convergence of `f` over `D` at the regular point `X` and of `h` over `E` at
  `T.lieMap X`, which is regular by `LeviTriple.toralRegular_lieMap_iff`;
- `SumsMatch` gives `D.sum f = E.sum h`.

The same argument, in both directions, is `tripleAssembly` in
`Langlands.Endoscopy.Nonstandard.TripleAssemblyProof`; here the tests are the
two fixed hyperspecial indicators.
