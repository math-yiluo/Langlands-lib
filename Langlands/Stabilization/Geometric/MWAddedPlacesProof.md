# Applying Proposition 8.1 at the added places

`Langlands.Stabilization.Geometric.mwAddedPlaces` proves
[`MWAddedPlacesStatement`](MWAddedPlaces.md). It constructs the local
model required by the fourth clause of
[`UnramifiedLeviTransferStatement`](UnramifiedLeviTransfer.md) and uses
the fifth clause to deduce vanishing.

## The set of places and ramification

Write \(U\) for the finite places in \(W\setminus V\). The bijection
`A.site` sends each place \(q\) of the splitting model \(Y\) to a place
of \(U\). The set `addedSet` is the image of \(U\) under the inverse
bijection. Thus \(q\) belongs to it, witnessed by `A.site q` (`all_sites`).
Strict inclusion gives a place of \(W\setminus V\), and admissibility
of \(G\) puts every infinite place in \(V\). The witness is therefore
finite and its inverse image proves `nonempty`.

By `A.ramified`, the datum flag holds exactly when the arithmetic datum
\(D\) fails the unramifiedness test at some `A.site q`. Such a place is
outside \(V\). Conversely, suppose every model place passes the test.
For a finite place outside \(V\) that lies in \(W\), apply this supposition
to its inverse image under `A.site`. For a place outside \(W\), apply
`A.outside`. This proves unramifiedness outside \(V\), giving the reverse
implication by contraposition (`ramified_iff`).

## Singleton inputs and the aggregate identity

At each \(v\in U\), the proof selects `FundamentalAt v` from the
exceptional hypothesis if \(v\in V_{\rm fund}\) and from the other
hypothesis otherwise. Each supplies the weighted identity when \(D\) is
unramified at \(v\). In particular, the exceptional hypothesis is vacuous
if \(V_{\rm fund}\subseteq V\).

For each Levi \(L\) and place \(q\), `single` takes the regular classes
to be the image of the generator map `(A.rows q).index`. An equality on
this image gives an equality on every generator, as required by the germ
hypothesis. In the unramified case, choose a generator of the given
regular class and apply the selected identity at `A.site q`, using
`A.site.symm (A.site q) = q`. In the ramified case the supplied rows give
endoscopic vanishing and a permutation preserving the weighted values.
Choosing a generator again gives the transfer factor transformation with
multiplier different from one. Neither choice requires injectivity.

`localModel` combines these singleton inputs with the two splitting laws,
the surjection onto the datum classes and the two identifications of
aggregate values at the top Levi. The fourth clause now gives (8.2) for
every datum class \(\ell\),
\[
  X.\mathrm{transferred}\ p\ (X.\mathrm{image}\ p\ m\ \ell)
  = X.\mathrm{endoscopicExpression}\ p\ m\ \ell.
\]
If \(D\) ramifies outside \(V\), `ramified_iff` supplies the flag for
the fifth clause. The right side vanishes, so the transferred value
vanishes as well.
