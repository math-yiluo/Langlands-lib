# Descent of the long operator by evaluation

For the two long images in AGIKMS, Theorem 6.5.1, p. 114, the middle and bottom flags map to and from induction at a maximal parabolic. This module proves a criterion for realizing a long map $T_s$ as an image in `Mixed.UpperSeries`.

Suppose that $q_s$ is an equivariant surjection from the middle induction to the maximal induction $I_s$, and $v$ is a fixed linear map from the maximal inducing space to the bottom inducing space. It suffices to check
$$
(T_s f)(1) = v((q_s f)(1))
$$
for every $s,f$, provided the translates of $v$ by the untwisted Levi representation separate vectors. For an irreducible inducing module, every nonzero $v$ satisfies this separation property, since the intersection of the kernels of its translates is an invariant proper subspace. The same property holds after translation by a lift by surjectivity of its Levi isomorphism.

`Descent.atPoint` applies the identity at one to right translates. `Descent.exists_embedding` composes $T_s$ with a linear section of $q_s$. The result acts by $v$ at every group element, independently of the choice of section, hence intertwines and recovers $T_s$ on composition with $q_s$. To prove injectivity, `Detects.section_zero` evaluates on all left Levi translates. The half modulus and the unramified twist are units, so separation forces every section value to vanish. `Image.ofEvaluation` assembles the factorizations across the whole line, with the required compact restriction formula.

The quotient and the identity at one still need to be supplied for the long operators in question.
