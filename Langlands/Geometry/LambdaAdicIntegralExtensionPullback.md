# Pullback of integral coefficient extension

For a scheme morphism \(f\colon X\to Y\), `proEtaleIntegralExtensionUpperStarIso`
identifies extension to the condensed integral ring followed by \(f^*\) with
\(f^*\) on lifted module sheaves followed by extension on \(X\).

The right adjoint of the extension first restricts along `discreteToIntegral`
and reads the result as an ordinary module-valued sheaf, then restricts
along the lifted ring equivalence. After the first two steps the action of
an integral scalar is the action of its corresponding constant global
section of the condensed coefficient ring.

The pushforward comparison in
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStar`
identifies this scalar action on a pushforward with the pushforward of the
scalar action. It applies to these sections of the integral coefficient ring.
The identity on the underlying abelian sheaves thus defines an isomorphism
of module sheaves, natural in the input module. Restricting along the lifted
ring equivalence commutes with pushforward since it acts sectionwise. The
mates correspondence for the two composite adjunctions gives the stated
pullback isomorphism.
