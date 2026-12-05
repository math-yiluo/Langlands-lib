# Complex points of affine fibres and their characters

Let \(q\colon Y\to X\) be an affine morphism of schemes over \(\mathbb C\), let
\(U\subseteq X\) be affine, and let \(x\) be a complex point of \(U\).
Write \(A=\Gamma(U,\mathcal O_X)\) and \(B=\Gamma(q^{-1}U,\mathcal O_Y)\).
The evaluation homomorphism at \(x\) makes \(\mathbb C\) an \(A\)-algebra.
The definition `complexAffineFibreCharacterEquiv` identifies the complex
points of \(Y\) over \(x\) with the complex algebra homomorphisms
\(\mathbb C\otimes_A B\to\mathbb C\).

The correspondence uses `complexSectionEvaluate_bijective` on the two
affine opens. A complex algebra homomorphism \(B\to\mathbb C\) represents
a point over \(x\) precisely when its restriction along \(A\to B\) is
evaluation at \(x\). The universal property of the tensor product,
implemented by `AlgHom.liftEquiv`, then gives the fibre character.
The theorem `complexAffineFibreCharacterEquiv_apply` computes its value on
\(1\otimes b\) as the evaluation of \(b\) at the point of \(Y\).

The module also shows that each point in an algebraic open has an affine
neighbourhood contained in that open, by applying the affine basis of a
scheme at the image of the closed point of \(\operatorname{Spec}\mathbb C\).
