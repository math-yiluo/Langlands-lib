# Linear evaluation of condensed sections on a geometric field

`fieldSectionsIso` is a natural isomorphism over an algebraically closed
field $K$. It identifies the global sections of a condensed
$\overline{\mathbf Q}_\ell$-module on $\operatorname{Spec} K$, viewed over
the unlifted coefficient field, with the vector space obtained by
`CondensedQbarGeometricEvaluation.fieldFiber`.

This is a comparison of two formal models used for the
[generic stalk in the support argument](GenericIntertwiners.md) of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, proof of Proposition 7.7.4.
The comparison itself comes from the coefficient constructions in
`WeilConjectures`.

`fieldSectionValue` first reads a map out of the regular module as a map
from the tensor unit of abelian sheaves. Evaluation at the terminal
pro-étale object is an additive bijection on these maps. Postcomposition
gives naturality. To check scalars, evaluate the endomorphism attached to
$a\in\overline{\mathbf Q}_\ell$ at the unit. The normalization of constant
sections in `Adic.CondensedModelScalars` gives the sheafification of the
constant bounded function with value $a$. Inverting the sheafification
comparison at the field point gives coordinate $a$ in the regular module.
Finally apply postcomposition with an arbitrary section to this equality
and the one for $a=1$ to obtain linearity on every module.
