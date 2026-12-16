# Archimedean substitution under the determinant-norm section

In rank two let $z_v(t)$ be `splitScalar v t`, the $v$-coordinate of the positive scalar section of determinant norm $t$. At every infinite place of the number field $K$, its scalar in the model field is the positive $(2[K:\mathbb Q])$-th root of $t$. The logarithm of that root is `splitShift K t`.

`MatchesSplitScalar` asks that the matrix substitution $p$ of a matching operator satisfy
$$
 p(z_v(t^n)g)=z_v(t)p(g)
$$
and that the weights of all lifts of $z_v(t)g$ take only finitely many values for fixed $g$ as $t$ varies.

`MatchesDilation.splitScalar` deduces this condition from `MatchesDilation`. In both the real and complex models the embedding used to form the positive idele carries a real scalar to that same scalar in model coordinates. Thus multiplying by the coordinate of the section is exactly the dilation defined by `splitShift`. Taking the $n$-th power multiplies the logarithmic shift by $n$. Applying the substitution law to section lifts gives the first assertion, and the second follows by inclusion in the finite weight set of the model ray.
