# The local torus slice for a regular twisted class

`RegularSlice.near` gives the descent to the centralizer needed for [local constancy of stable orbital sums](RegularDetection.md). Let $p$ be [strongly regular](Source.md) in a connected reductive group $J$ with geometrically inner twist $\varphi$, over a nonarchimedean local field. Every neighbourhood $U$ of $p$ meets each sufficiently nearby rational twisted orbit in a point $q$ with $q p^{-1}$ in the twisted stabilizer of $p$.

Put $\sigma=\operatorname{Int}(p)\circ\varphi$ and take the smooth fixed group $i:Z\to J$ from a regular model. The map
$$ (g,z)\longmapsto g^{-1}i(z)\sigma(g) $$
sends $(1,1)$ to $1$. On the dual numbers its differential takes $(x,w)$ to $-x+di(w)+d\sigma(x)$. To see surjectivity, put $D=1-d\sigma$. The [semisimplicity calculation](AuxiliaryProjectionDifferential.md), applied by `sub_adjointDifferential_of_twistedSemisimple`, shows that $D$ is injective on its image, hence bijective there. Given $v$, choose $x'$ in the image with $Dx'=Dv$. Then $v-x'$ is in the kernel, which consists of images under $di$ by the representing property on dual numbers. Writing $x'=Dw$ gives the desired decomposition with first argument $-w$.

The source is smooth, so tangent surjectivity places $(1,1)$ in the smooth locus. `near_image` restricts to that locus and applies `isOpenMap_smoothSchemePointMap` on points over the complete field. Restricting the second coordinate by $i(z)p\in U$ still gives a neighbourhood of $1$ in the image. Right multiplication by $p$ gives the asserted neighbourhood, since the translated map is the twisted conjugate of $i(z)p$ by $g$.
