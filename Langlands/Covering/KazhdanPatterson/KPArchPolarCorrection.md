# Correcting a square by a commuting involution

`CorrectsTrace r g` requires $r^2=1$, $rg=gr$ and positive determinant and normalized trace for $rg$. `exists_correctsTrace` supplies such an $r$ for every real invertible two by two matrix of nonzero trace. For positive determinant use $I$ or $-I$ according to the sign of the trace. For negative determinant put $t=\operatorname{tr}g$ and $D=t^2-4\det g>0$. The formula
$$
 r=(2g-tI)/\sqrt D
$$
comes from the characteristic equation. Direct expansion gives $(2g-tI)^2=DI$, $\det(2g-tI)=-D$ and $\operatorname{tr}((2g-tI)g)=D$. This proves `correctsTrace_reflection`, including when the trace is zero. In every case $(rg)^2=g^2$ lies in the polar domain by `CorrectsTrace.sq_mem`.

Let $p:E\to\mathrm{GL}_2(\mathbb R)$ be a covering homomorphism of topological groups with central kernel of exponent dividing two. If $p(b)=r$ and $p(e)=g$, `PolarSection.lift_sq_corrected` proves
$$
 \sigma(g^2)=b^2 e^2.
$$
Indeed $be$ differs from $\sigma(rg)$ by a kernel element. By the conjugation theorem of `KPArchPolarConjugation`, $b$ commutes with $\sigma(rg)$ since $r$ commutes with $rg$. Centrality implies $b$ commutes with $be$ and hence with $e$. The square of $be$ is therefore $b^2 e^2$, and the kernel condition makes it equal to $\sigma(rg)^2$. The positive trace square law gives the claim. This identifies the correction as the square of a lift of the involution, leaving its value in a particular cover to the multiplication law of that cover.
