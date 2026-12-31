# A rational slice at a twisted semisimple point

For a semisimple point $p$ with smooth affine centralizer model $i:Z\to J$, `SemisimpleModel.sliceMap` is the morphism
$$ (g,z)\longmapsto g^{-1}i(z)\operatorname{Ad}_p(g),\qquad
   \operatorname{Ad}_p(g)=p\varphi(g)p^{-1}. $$
Multiplication on the right by $p$ gives the twisted conjugate of $i(z)p$. The formula on generalized points is `sliceMap_eval`.

Suppose $J$ is connected reductive, affine and locally of finite type over a characteristic-zero nonarchimedean local field and $\varphi$ has finite geometric outer order. `SemisimpleModel.near` proves that, for any neighborhood $U$ of the identity in $J(F)$, every rational point sufficiently close to $p$ is rationally twisted conjugate to $up$ for some $u\in U$ in the twisted centralizer of $p$.

This local tool for transfer near a semisimple class (Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I.4.11(i)) generalizes the argument of `RegularSlice.near`. Write $a$ for the differential of $\operatorname{Ad}_p$. By `TwistedSemisimple.ker_displacement`, $\ker(1-a)^2=\ker(1-a)$. Finite-dimensional linear algebra gives every tangent vector in the form $-x+y+a(x)$ with $y$ fixed by $a$. Representability lifts $y$ to the Lie algebra of $Z$. The dual number calculation thus gives tangent surjectivity at the identity pair. The smooth locus and openness on rational points, as in `RegularSlice`, give a neighborhood of the identity in the image while keeping $i(z)$ in $U$. Translating back proves the assertion, including at singular semisimple points.
