# The Langlands projection of the sorted standard module

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §3.3,
pp. 68–69, identify the induction of the Levi representation with a subspace
of the reversed induction. Lemma 3.3.1 gives its quotient map from the
globally ordered module. This file constructs that composite in the p-adic
case and states the assertion for general ordered rows.

## Input on the Levi

Let \(B\) have positive total rank, let \(S\) refine \(B\), and let
\(\delta_{gj}\) be irreducible admissible tempered representations. The real
exponents \(v_{gj}\) decrease strictly with \(j\) in each row \(g\). Write
\(X_g\) for the normalized product of the \(\delta_{gj}|\det|^{v_{gj}}\).

`UnitaryRowQuotients` means that each given \(\pi_g\) is unitarizable and is
an irreducible quotient of \(X_g\). In §3.3 these are the properties of the
Levi factors of \(\pi_\psi\) used in the GL argument. They are explicit
hypotheses here. No quotient map of the globally ordered module, uniqueness
of a row quotient or irreducibility of the outer induction is assumed.

## Map and assertion

`firstBlocks` reads the \(\delta_{gj}\) in row order on \(D=B.\mathrm{flatten}(S)\).
`firstParameter` is the corresponding list \(s\) of exponents in complex
coordinates, written with zero outer shift to match `rowQuotient`.
Let \(r\) read the labels of \(D\) in weakly decreasing order of exponent.
Let \(Q\) be regular normalized presentations for `rowReversals`, and let
\(L_g\) be their images in the twisted product model. `rowImages` denotes
the resulting family. The composition `langlandsProjection` is

\[
 I_{r^{-1}D}(r^{-1}\delta,r^{-1}s)
 \xrightarrow{A} I_D(\delta,s)
 \xrightarrow{q_0} I_B(L,0).
\]

Here `IsReorderingValue` fixes the normalized operator \(A\) and its target
transport. The second arrow is `rowQuotient` for the row reversals at outer
shift zero. The two use the same additive character and self-dual Haar
measure. The conditions providing such \(Q\) and \(A\) are stated in
`RowQuotientStatement` and `ReorderingNonzeroStatement`, respectively.

`LanglandsProjectionStatement` asserts the following for every such choice.

* \(L_g\) is the irreducible head of \(X_g\) and is isomorphic to \(\pi_g\).
  The representation \(I_B(L,0)\) is isomorphic to the normalized induction
  of the given \(\pi_g\).
* The map \(q_0 A\) satisfies `IsStandardProjection`. It is nonzero and
  surjective, its target is the irreducible head of its source, and every
  intertwiner between these representations is a scalar multiple of this
  map. The head assertion includes equality of the kernels of irreducible
  quotient maps.

The last scalar assertion records the precise multiplicity property used
in `Langlands.Endoscopy.ArthurQuotientStatement`. It is a consequence of
the head property and Schur's lemma for the irreducible admissible target.
For the image realization of §3.3 the factors \(L_g\) themselves are used
in the target. Thus the map is independent of a choice of isomorphisms
from \(L_g\) to the given \(\pi_g\).
