# Simultaneous selection of classes and traces

For an admissible irreducible of a product group fixed by a product twist,
`TwistedExtension.Fixed.selected` gives an extended irreducible of the
second factor whenever the first factor matches the prescribed type.
The match is an equivalence of representations. Transport the involution
on the multiplicity space across the identification with the second
factor of the chosen tensor model. `Fixed.eval_selected` computes the
selected trace exactly by this extension, using invariance of the twisted
trace under transport.

`TwistedExtension.TraceBound.select` shows that the ordinary projection
`OrdinarySelection.project` and twisted evaluation `Selector.eval`
preserve `TraceBound` when applied together. Induct on the sum defining
the bound. For an ordinary simple class whose twisted contribution is
zero, factor it as an external tensor. The ordinary projection either
keeps one middle class or vanishes. For a fixed step use that same
dichotomy on its chosen model. A match gives the transported trace above,
and a mismatch gives zero by `TensorPiece.character_zero`. Additivity
combines these calculations with repetition allowed.

This is a derived product group lemma for the twisted Jacquet selection
in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix
C.2–C.4. It uses irreducible product factorization term by term and
requires no exactness of the multiplicity space functor.
