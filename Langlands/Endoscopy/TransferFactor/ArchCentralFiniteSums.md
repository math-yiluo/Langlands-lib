# Central translates represented by finite sums

`Interpolates.finiteSums` extends the finite interpolation of a functional
\(d:X\to\mathbb C\) from rows \(E:X\to(R\to\mathbb C)\) to the linear
extensions of \(d\) and \(E\) on finitely supported combinations of
elements of \(X\). The proof interpolates once on the union of the
supports and interchanges the finite sums.

Let \(S_z,T_z\) be two families of such combinations indexed by a group
and let \(a\) be a character with values in \(\mathbb C^\times\).
Writing a hat for linear extension, `AlignedSums` means
\[
  \widehat E(T_z)=a(z)\widehat E(S_z)
\]
at every \(z\). Terms on the two sides need no common indexing.
`AlignedSums.of_move` derives this from equality at one when the two
row vectors transform by the same map, with the additional character
on the target. `AlignedSums.values` applies `Interpolates.scale_eq`
to the extended interpolation. This gives the same identity with
\(\widehat d\) in place of \(\widehat E\).

## Comparison at conorms

Fix one pair of global functions \(f,g\) and use the positive twisted
centre as the indexing group. `ConormSums` requires that for each
admissible triple, linked rational conorm and choice of target orbital
data, there be a functional \(d\) interpolable from \(E\) such that
\[
 \begin{aligned}
   O_{\rm special}(\operatorname{translate}_z f)&=\widehat d(S_z),\\
   O_{\rm stable}(\operatorname{shift}_{m.n(z)} g)&=\widehat d(T_z).
 \end{aligned}
\]
The functional can depend on the conorm data, and must work for every
translate. The expansions \(S,T\) are fixed across all those data.
This is a hypothesis on actual orbital integrals, including at singular
conorms. The criterion does not construct adelic decompositions.

`ConormSums.weighted` substitutes the expansions in `AlignedSums.values`.
For a trivial relative character, `matchesTranslates` gives
`OrbitalAverage.MatchesTranslates` for the fixed functions. When the
ambient group is connected reductive, `matchesTranslates_of_exponent`
also suffices with a common positive exponent killing the character,
since `exists_root` gives divisibility of the positive twisted centre.
Finally `averagedMatching` invokes `OrbitalAverage.averaged` for the
given measures, assuming its `Inputs`, quasi-semisimplicity at one,
split regularity and the source and target test conditions.
