# Extending a quasi-split inner model

For a connected reductive group $G$ over $k$, let $Q$ be the model of a
quasi-split inner-form presentation. Over any field extension $K/k$,
`QuasiSplitInnerForm.nonempty_iso_model_fieldExtension` identifies $Q_K$ up
to isomorphism with the model of any presentation of $G_K$. This extends the
comparison of quasi-split models over a single field to the situation of
localizing a global presentation.

The finite Galois cover giving the original family pulls back to a
surjective étale cover. Its discrepancy cocycle pulls back as well, and
naturality supplies the required inner discrepancy after every further
restriction. The argument works even when the pulled-back cover is
disconnected.

The quotient by the centre remains an fppf quotient after base change,
and the pulled-back action still restricts to conjugation. Choose an
adjoint quotient for $G_K$ and reverse the family to see $Q_K$ as an
étale inner form of $G_K$. It is quasi-split by extension of the geometric
Borel. The second model is also a quasi-split étale inner form of $G_K$,
so uniqueness in `reductiveSemilocalQuasiSplitInnerForm` gives the result.
