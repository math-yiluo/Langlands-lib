# The opposite operator in the original inducing space

This module deals with an identification of induced representations needed when composing two opposite operators as in [AGIKMS, Appendix A.6, p. 151](https://arxiv.org/abs/2410.13504v3). It applies to any Weyl lift $w:P\to Q$ with the reverse lift chosen to be `w.inverseLift`.

For an inducing representation $\sigma$ and parameter $\nu$, applying the two successive Levi pullbacks gives $\sigma$ itself. The proof of `inverse_act` compares the actions on vectors using the inverse identities for the continuous group isomorphism. The corresponding equality `inverse_parameter` follows from the continuous linear equivalence on complex parameters.

`w.returning` uses these equalities to give the reverse operator target $I_P(\sigma,\nu)$. `returning_apply` shows that its output section has exactly the same values on the group as before the identification. In particular the identification introduces no scalar or group translation.

`Wall.identify` transports an intertwiner along equalities of the target data. Eliminating those equalities for whole families preserves `CurveRegularity` and `Along`. Applied to the reverse continuation with unitary inducing data on an admissible curve $z\mapsto w(p(z))$, this proves `curveRegularity_returning`. For `along_returning`, assume also that the reverse height lies on the line through $w_{\rm split}^{-1}H$ and $p(z)(H)=z$. Evaluation on this line commutes with transport of parameters. Thus the comparison `saturatedValue_along` holds in the original coordinates and the reverse values agree in compact pictures over entire fibers above punctured neighborhoods.
