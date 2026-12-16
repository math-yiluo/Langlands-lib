# From the relative local invariant to Tate's subgroup conditions

`LocalTateClassStatement` gives a reduction of the finite cohomological
hypotheses in Tate–Nakayama to `FiniteInvariantStatement`. It is stated
for a finite Galois extension \(E/F\) of nonarchimedean local fields
inside a separable closure \(K/F\). Only the base field \(F\) needs a
specified local field structure. The statement accepts any finite
enumeration of \(\operatorname{Gal}(E/F)\).

Assume `FiniteInvariantStatement`. If \(a\in H^2(E/F,E^\times)\)
has invariant \(1/[E:F]\) modulo the integers, then for every subgroup
\(S\le\operatorname{Gal}(E/F)\)

* \(H^1(S,E^\times)=0\),
* the restriction of \(a\) has order \(|S|\) and generates
  \(H^2(S,E^\times)\).

These are `Langlands.Tate.IsTateClass` for the actual
`ClassFieldTheory.Local.unitsRepresentation F E`. They imply the
Sylow conditions in Serre, *Local Fields*, Chapter IX, §8, Theorem 14,
p. 149. This module states the implication.

To derive it mathematically, use the fixed field \(L=E^S\). Under
\(S\simeq\operatorname{Gal}(E/L)\) the action is the ordinary action
on units, so Hilbert 90 gives the first assertion. The finite invariant
hypothesis for \(E/L\) identifies its second cohomology with the subgroup
of \(\mathbb Q/\mathbb Z\) killed by \([E:L]\). The restriction formula
multiplies the value \(1/[E:F]\) by \([L:F]\), giving \(1/[E:L]\),
which generates that subgroup and has order \([E:L]=|S|\).
The argument allows ramification and positive characteristic.
