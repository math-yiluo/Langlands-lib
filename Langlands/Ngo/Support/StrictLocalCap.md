# Cap operators on the strict local base

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.6.1, pp. 125–126, restricts the relative cap product to classes from the special fibre. Taking one generator in homological degree one gives an operator of cohomological degree $-1$. `StrictLocalCapStatement` states this construction for a supplied action morphism in the bounded constructible category.

Let $X$ be the spectrum of a strictly henselian local ring with Noetherian underlying space. Write $t$ for its closed point, $H$ for a bounded constructible complex, and $\mathbf 1$ for the coefficient object. The monoidal structure used here comes from closure of bounded constructible complexes under derived tensor product and the inclusion of the tensor unit. The commutation with shifts is the restriction of that on the derived category.

`capSourceIso` identifies the complex concentrated in degree $-1$ with value the regular module and the image of $\mathbf 1[1]$. Via this identification `capClassValue` evaluates a morphism $a\colon\mathbf 1[1]\to H$ on the unit and takes the geometric germ. At $t$ this is a bijection onto $H^{-1}(H)_{\bar t}$. The value at another point agrees with any transport of germs along the corresponding morphism of site points.

For $c\colon H\otimes A\to A$, `capGenerator` is the transpose $A\to A[-1]$ of
$$
 A[1]\simeq(\mathbf 1\otimes A)[1]\simeq\mathbf 1[1]\otimes A
 \xrightarrow{a\otimes 1} H\otimes A\xrightarrow{c}A.
$$
If $b\colon A\to B$ intertwines $c$ and $d\colon H\otimes B\to B$, then $b[-1]$ after the operator of $c$ equals the operator of $d$ after $b$. In particular the same construction applies to equivariant actions. The statement does not identify the stalk of $H$ with a Tate module or assert that a given action represents the geometric cap product.
