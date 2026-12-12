# Uniform limits of directional derivatives

The internal lemma `smooth_word_limits_of_uniform` treats functions on an open
subset of a finite dimensional real normed space with values in a real normed
space. A word is a finite list of directions. For each index of a sequence,
suppose the functions attached to all words are differentiable and the derivative
of the function for $w$, evaluated at $Y$, is the function for $Y::w$. If each
word has a uniform limit on the open set, all the limits are smooth there and
satisfy the same identities.

To see this, identify the space of continuous linear maps with a finite product
of copies of the target by evaluation on a basis. For a fixed word, uniform
convergence for the words obtained by adding each basis vector gives uniform
convergence of the Fréchet derivatives by the uniformly continuous inverse
identification. Uniqueness of pointwise limits after evaluation gives the
expected value in every direction. Mathlib's
`hasFDerivAt_of_tendstoUniformlyOn` now gives the derivative of the limit.
Induction on the order of differentiability for all words at once, using the
criterion in terms of evaluated derivatives, gives smoothness. The lemma is
used for pullbacks of functions on the Cartan cover.
