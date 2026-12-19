# Cartan weights on a split layer

Let $e$ identify the direct sum of the split part and a Cartan subalgebra
$T$ of the zero Levi with a Cartan subalgebra $H$ of the group by addition.
`joinCartanWeight e μ η` takes the value $\eta(t)+\mu(a)$ at $e(a,t)$.
The two restrictions determine this form, and joining commutes with addition.

Suppose the weight spaces on a compact Cartan $C$ span the Harish-Chandra
module of a Hilbert representation $F$, and `IsCartanWeightTransport` holds
from $C$ to $H$ with parameter map $f$. Then `splitWeightFactor_ne_bot_iff`
says that the $T$-weight $\eta$ occurs on the split layer $F_\mu$ exactly when
some occurring weight $\omega$ on $C$ satisfies
$f(\omega)=\operatorname{joinCartanWeight}(e,\mu,\eta)$.

The argument uses the single invertible linear map in the transport hypothesis.
The image of a weight vector satisfies both eigenvalue equations by restriction
along the two summands of $e$. For the converse, the transported vectors span,
and each lies either in the span of the indicated $T$-weight spaces in $F_\mu$
or in the sum of the other split layers. Independence of the split weight spaces
eliminates the latter sum on $F_\mu$, giving `iSup_splitWeightFactor`. Independence
of Cartan weight spaces for the zero Levi then excludes any further $T$-weights.
