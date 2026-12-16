# Component valuations on a finite product of fields

`Langlands.CommutativeAlgebra.ProductDVRValuationStatement` uses compatible
product presentations of a homomorphism $g:R\to E$. The factors are discrete
valuation rings $D_i$ and their fraction fields $L_i$. The presentations must
identify $g$ with the product of the inclusions $D_i\to L_i$.

The statement gives a bijection $c$ of the finite index set with the
connected components of $\operatorname{Spec}R$. For each $i$ the pullback of
every prime of $D_i$ along the coordinate projection lies in $c(i)$. It
gives a surjective homomorphism

$$
v:E^\times\longrightarrow\mathbb Z^{\pi_0(\operatorname{Spec}R)}
$$

with kernel the image of $R^\times$. `Multiplicative` encodes addition in
the target. For a uniformizer $\pi_i$ of $D_i$, fixed for each factor, the
$i$-th coordinate of every $x\in E^\times$ is a unit in $D_i$ times
$\pi_i^{v(x)(c(i))}$. This fixes the normalization and sign of each valuation.

This auxiliary statement isolates the algebra in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.6.2, printed p. 46
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
For the normalized spectral order, taking the quotient by its units gives
the free abelian group described there. The presentation by arbitrary finite
products makes explicit that the valuation calculation itself needs no
assumption on residue characteristic. This file states the result.
