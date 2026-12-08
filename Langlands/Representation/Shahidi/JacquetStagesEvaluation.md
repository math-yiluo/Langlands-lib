# Evaluation of induction in stages at a parabolic translate

`flattenInnerEvaluation_external` moves right translation in each inner
representation to the corresponding evaluation point. It checks this on pure
tensors, using \(f_i(1\cdot m_i)=f_i(m_i)\) in the inner induced functions,
then uses the tensor linear maps to obtain the identity on the whole
coefficient space.

`flattenProductInduction_eval_parabolic` applies covariance of the outer
normalized induction before the identity-evaluation formula for the flattened
section. The result evaluates the inner sections at the Levi projection of
the parabolic element and retains the outer half-modulus as its scalar.
This is the evaluation used for Jacquet points obtained by successive block
Weyl and radical translations.

The use of normalized induction in stages in the local-coefficient
factorization is in Shahidi, *On certain L-functions*, Amer. J. Math.
103 (1981), pp. 338–340.
