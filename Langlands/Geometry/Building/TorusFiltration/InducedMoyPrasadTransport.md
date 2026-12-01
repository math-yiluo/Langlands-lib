# The minimal congruent Moy–Prasad isomorphism for induced tori

Let \(F\) be a nonarchimedean local field, \(\Omega\) its separable closure, and
\(K\subseteq\Omega\) its maximal unramified extension. Fix an induced torus
\(T\) over \(K\). The construction works in mixed and equal characteristic,
with the valuation normalized over \(F\).

An `InducedWeilPresentation` of \(T\) consists of a finite index type \(I\),
finite intermediate extensions \(K\subseteq E_i\subseteq\Omega\), and an
isomorphism \(e : T \simeq W\) with
\(W = \operatorname{Res}_{(\prod_i E_i)/K}\mathbf G_m\). The extensions \(E_i/K\)
are separable since \(\Omega/K\) is separable. The index type may be empty, as
in the rank-zero presentation.

`nonemptyInducedWeilPresentation` supplies a presentation for each induced
torus. It first obtains a finite Galois splitting field \(L\) embedded in
\(\Omega\) from `localTorusSplittingData`. The theorem
`inducedTorusWeilDecomposition` presents \(T\) using intermediate fields of
\(L/K\). The proof lifts the finite index type into the universe of the
coefficient fields, then maps the intermediate fields into \(\Omega\) along
\(L\hookrightarrow\Omega\). Reindexing and the individual field equivalences
give an equivalence of the two product algebras. `WeilGm.commCongrIso`
transfers this equivalence to the Weil restrictions and gives the required
isomorphism on composing with the decomposition.

For \(0<r\le s\le 2r\), `minimalCongruentMoyPrasadOfWeilIso` is the composite

\[
T(K)_r/T(K)_s \xrightarrow{e} W(K)_r/W(K)_s
\xrightarrow{\mathrm{MP}_W} \mathfrak w(K)_r/\mathfrak w(K)_s
\xrightarrow{d(e^{-1})} \mathfrak t(K)_r/\mathfrak t(K)_s.
\]

Here the points and Lie lattices are the minimal congruent filtrations.
The isomorphism transfers inducedness from \(T\) to \(W\). The construction
uses the affineness of induced tori to form both quotients.
The point and Lie equivalences come from `QuotientFunctoriality`, and
\(\mathrm{MP}_W\) is `InducedTorusShallow.minimalCongruentMoyPrasadOfWeil`.
Under the Weil coordinates it is the quotient map given by subtracting one
from each coefficient of the point. The Lie quotient is written
multiplicatively using Lean's `Multiplicative` type synonym. The endpoint
\(r=s\) gives trivial quotients. `minimalCongruentMoyPrasadOfInduced` applies
this composite to a presentation chosen by `Classical.choice`.

This implements the induced-torus construction of Kaletha–Prasad,
*Bruhat–Tits Theory. A New Approach* (2023), Proposition B.6.9, printed
pp. 673–674 (PDF pp. 704–705). The passage from the standard filtration in the
source to the minimal congruent filtration uses the comparison on induced
tori in Corollary B.10.13, printed pp. 691–692 (PDF pp. 722–723), as implemented in
`InducedMoyPrasad`.

Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
