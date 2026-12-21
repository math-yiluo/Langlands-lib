# Inversions in diagram coordinates

`DiagramRootChart.Place` pairs a representative of a restricted root orbit
up to sign with an embedding of its root field. `CorootSystem.Inverts`
tests whether a positive root becomes negative under the inverse Galois
element. On a symmetric orbit this requires a positive embedding with
negative inverse image. On an asymmetric pair there is a positive member
above every embedding, possibly in the opposite orbit. A change of sign
in either direction contributes, and `coroot` inverts the coroot map
for a negative embedding.

For ratios unchanged by sign, `change_apply` writes the change of the
splitting as the product over this finite set. The proof expands the
product over a dependent sum, then checks the two orbit types using the
formulas for the individual changes. For the type R3 change, all ratios
are one except on multipliable orbits, where they equal two. Filtering
the inversion set accordingly gives `typeThree_apply`. An index of the
filtered set records the doubled root via its indivisible partner.

In `Expression`, the adjacent components of a word are labelled once
each by these doubled inversions. The hypotheses specify the labels
and the transport of the local highest coroots at two. `Expression.compare`
then applies `FoldedLift.compare_word` to obtain the folded representative
by multiplying the ambient one on the left by the inverse of the
change cocycle in the geometric group. This connects the product in
Kottwitz–Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §§3.4–3.5, equation (3.5.1), to the same orbit
coordinates used for the pairing in `DiagramChange`. Existence of
such expressions for a given pinning is a separate geometric question.
