# Separation by finite Artin symbols

`Langlands.ClassFieldTheory.Local.Artin.FiniteSymbolSeparationStatement`
concerns a nonarchimedean local field \(K\) in `Type` of any characteristic.
It asserts three facts.

1. Every \(x\ne 1\) in \(K^\times\) is excluded from the norm group of some
   finite abelian extension in `SeparableClosure K`.
2. In any separably closed overfield \(\Omega\), equality of geometric Artin
   symbols on every finite abelian intermediate field implies equality in
   \(K^\times\).
3. If one \(K\)-automorphism of \(\Omega\) is an arithmetic Artin lift of
   both \(a\) and \(b\), then \(a=b\). The automorphism itself need not be unique.

Here \(K^\times\) is the full multiplicative group. The conventions of
`Artin.FiniteArtin` give the arithmetic symbol of \(a\) as the geometric
symbol of \(a^{-1}\). No choice of a lift or of a Frobenius is required.

This is a derived local class field theory input for the reciprocity
normalization in Kaletha, *On L-embeddings and double covers of tori over
local fields*, §2 p. 1235 and §3.4 pp. 1243–1246. It extends the separation
argument of `TorusLLC.NonarchReciprocity.eq_of_symbols` to include equal
positive characteristic and to allow a separably closed overfield. In place
of the \(p\)-adic `NormSubgroupsSeparatePoints`, one can use the finite
abelian norm containment in
`LocalClassFieldTheory.standardLubinTateFiniteAbelianCompositum_nativeNormSubgroup_le`.
The kernel identity `geometricFiniteArtin_ker` and compatibility under
restriction then give the second assertion, and inversion gives the third.
The universe of the base field agrees with that norm containment theorem.
