# Trace duality including monodromy

`oppositeRootMatrices` uses the complex bilinear pairing
$$
(y,x)\longmapsto\operatorname{tr}(S(y)R(x)).
$$
The condition on the two images lets us test a vector with matrix $X$ against
a vector with matrix $X^*$. The trace of $XX^*$ vanishes only if $X=0$.
Together with injectivity this proves separation on each side. In finite
dimension this makes the pairing perfect and defines a linear equivalence
$B\to A^\vee$.

Conjugation preserves the trace of a product. With negative transpose on
both arguments the signs cancel, and transposition reverses the product.
Cyclicity and invariance of trace under transpose recover the same pairing.
Applying this identity with the inverse action on the second argument gives
equivariance for the contragredient action.

Finally, cyclicity gives
$$
\operatorname{tr}([N,Y]X)=-\operatorname{tr}(Y[N,X]).
$$
This is precisely compatibility with the negative dual of monodromy. Invert
the resulting equivalence to obtain the asserted direction.
