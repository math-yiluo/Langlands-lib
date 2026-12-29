# Globalization at a finite place after changing the base

`Langlands.Stabilization.Local.FinitePlaceGlobalization.globalize`
proves `FinitePlaceGlobalization.Statement`. This is the field and
cohomology part of the p-adic argument in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.9,
pp. 1249–1253, for the proposition of X.7.4, pp. 1233–1234.
The starting point is a Levi pair over a prescribed central cocycle
at \(P=F_p\). The passage between such pairs and endoscopic data with
a matching element lies outside this theorem.

## Choosing the fields

Apply `LeviComparison.compare_classes` to the supplied pair \(y\)
over \(a_0\), using surjectivity of the finite Galois quotient \(r\).
This gives a pair \(x_0\) for the full complex projecting to \(y\),
with central image the class of \(a_0\). Apply `PadicSplitting.split`
to its class with the geometric Weil reciprocity map of \(K\). This
gives an auxiliary extension \(E_0/K\) and a homomorphism \(\phi\)
into the fixed part of the kernel of the differential. Over every
further local extension the character on the splitting kernel is
expressed by \(\phi\) and an unramified character.

Now use `FieldTower.realize` with \(S=E_0\). It gives a new base
\(B/F\), a place \(t\mid p\), a finite Galois extension \(N/B\)
containing the given \(E\), and a unique place \(v\mid t\) in \(N\).
Write \(T=B_t\), \(L=N_v\) and \(d\)
for the canonical embedding of \(T\) in \(L\). The given map \(f\)
and the resulting \(b,g\) satisfy
\[
 P\xrightarrow{f}K\xrightarrow{g}L
 \quad=\quad P\xrightarrow{b}T\xrightarrow{d}L .
\]
Here \(b\) is the canonical isomorphism of completions and \(L\)
contains a copy of \(E_0\) over \(K\).

## Comparing the two Weil maps

Write \(W(i)\) for the contravariant map of local Weil groups attached
to an embedding \(i\). The auxiliary choices of maps of algebraic
closures matter in this diagram. `FiniteGaloisTower.extensionWeilMap_comp`
expresses both composites via the same direct map, with conjugations
by the respective tower corrections \(\alpha,\beta\).
In `transport` we take
\[
 u = \operatorname{Ad}(\alpha\beta^{-1}) W(b).
\]
The calculation `cancel_conjugation` shows that
\(uW(d)=W(f)W(g)\) on the actual Weil groups. In particular the image
of \(W(d)\) lies in the kernel of \(ru\). Write \(e_L(w)\) for
`reciprocityUnits` at \(w\in W_L\) for any geometric reciprocity
map at \(L\). The formula from the splitting step becomes
\[
 x_0.f\bigl(u(W(d)(w))\bigr) = \phi\bigl(\psi(e_L(w)^{-1})\bigr).
\]
Here `completion_character` transfers continuity of \(\psi\) to the
completion topology and shows that \(\psi\) is trivial on the units
of the valuation ring.

## Extending the class and correcting its central representative

Fix the global Weil system and the local map \(j\) at \(t\), and
write \(q\) for the projection to \(\operatorname{Gal}(N/B)\).
At level \(N\) the local relative Weil map can involve a conjugation.
This leaves the kernel of the projection unchanged. By the local
relative Weil map kernel formula that kernel is the image of \(W(d)\).
Also \(qj\) is onto by `projection_onto`, since \(v\) is unique.
Hence \(ru\) factors through \(qj\) by a surjection \(\pi\).

In `extend_pair`, `reindex` uses \(\pi qj=ru\) to keep both
coordinates of the pullback of \(x_0\) while replacing the action by
\(\sigma\pi\) through \(qj\). Thus the first coordinate is
\(y.f\circ u\) and the second projects to \(y.b\).
Apply `NormPowerExtension.globalize` with the single character
\(\psi\), indexing by `Unit` and composing \(\phi\) with evaluation
at `()`. It gives a global twisted class with this localization and
with character on \(\ker q\) induced by the idèle class norm of
\(N\) raised to the resulting complex exponent and followed by \(\phi\).

`CentralImage.centralize` makes the central image single-valued and
compatible with restriction. `reindex_image` preserves the witnesses
of this relation under the equality \(\pi qj=ru\). Therefore a
representative \(a_1\) of the global central image restricts to a
cocycle in the class of \(a_0\circ u\). The quotient definition gives
a central element whose coboundary on \(W_T\) is
\((a_0\circ u)/(a_1\circ j)\). `correct` takes the coboundary of the
same element for the global action. It is continuous in each coordinate
because this action factors through the continuous projection to the
discrete finite group. Multiplying \(a_1\) by this coboundary gives a
representative \(a\) with \(a\circ j=a_0\circ u\), as required.
