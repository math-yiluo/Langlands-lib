# Normalized integrals and the upper Whittaker equation for complete linear flags

Let \(K=\mathbb R\) or \(\mathbb C\), fix \(a\in\mathbb R^\times\), and
let \(w\) be the pinned lift of a permutation \(p\) for the complete
flag in \(\mathrm{GL}_n(K)\). Write \(\pi\) for the representation of
the full diagonal Levi. The predicates `glRealNormalization` and
`glComplexNormalization` specify integral data as follows.

* Exponent-zero characters \(\delta_i\) give the action of the
  restriction of \(\pi\) to the zero Levi, in the sense of
  `HasEntryCharacters`.
* The target measure uses the signed entry frame at the self-dual
  scale. In diagonal coordinates \(u\) the multiplier is
  \[
     \prod_{i<j,\ p(j)<p(i)}
     \operatorname{pinned}_{\delta_i\delta_j^{-1}}(u_i-u_j).
  \]
  The complex case uses the trace character. `IntegralData.Matches`
  allows a positive rescaling of the measure compensated by the
  inverse scalar change, with the comparison of multipliers on a
  nonempty open set.

Assume \(\pi\) is irreducible and unitary and `FlagPair.Returns` holds.
This allows either equivalence under the ordinary action or equivalence
under the twisted action with the inverse twist. Set \(t\) equal to the
split parameter `phaseParameter` of \(\pi\). The theorems
`glReal_normalized` and `glComplex_normalized` give existence of the
specified data and a unique operator \(A\) satisfying `UpperComparison`
that is the sole regular value at \(t\) for **all** such data. In
particular no character presentation needs to be supplied. The proof
uses `ArchimedeanEntryCharacter` to produce one presentation and
`ArchimedeanEntryValue` to get data with the precise measure and
scalar. For any other presentation the same regular value theorem
applies. Uniqueness in the upper comparison identifies the operators.

`glReal_whittaker` and `glComplex_whittaker` now take any such integral
and any regular value \(A\) at \(t\). For the same Haar measure on the
upper unipotent and the same nonzero continuous inducing form, take
entire Jacquet families \(\Omega,\Omega_w\) for the restricted action
and its transport by \(w\), using `upperCell` and the positive simple
sum character. Then
\[
  \Omega_w(wt)\circ A=\Omega(t).
\]
The proof identifies the given value with the common operator and
applies `UpperComparison.equation`. The upper comparison also gives
nonvanishing families. No identification of the target inducing
representation with the source enters the displayed composition.

This specializes the normalization of AGIKMS v3 §1.7, pp. 24–25,
and the Whittaker comparison of Theorem 1.8.1, p. 27, to complete
linear flags. The argument here uses the diagonal Levi throughout.
