# Real elliptic transfer at the central Tate normalization

For $d<0$ let $T$ be the norm-one ellipse. The complex linear map `realTransfer a μ dt t` sends smooth compactly supported tests on $\mathrm{SL}_2(\mathbb R)$ to smooth tests on $T$, using the coordinate spaces `RealSheets.groupTests` and `RealSheets.torusTests d`. The additive character is $x\mapsto\exp(2\pi i ax)$, $t$ is the pinning scale and $\mu,dt$ are the group and torus measures. This specializes the smooth transfer formula to the [central real Tate epsilon](RealLambda.md).

With compatible quotient measures for any nonnorm representative, `realTransfer_explicit` evaluates the result at $z=r+b\eta$ for $b\ne0$ as
$$\operatorname{sgn}(t)\operatorname{sgn}(a)\,2i\sqrt{-d}\,b\,(O_0(f)-O_1(f)).$$
Here the first orbital integral is based at $M_d(z)$ and the second at its scaled representative. This follows from the ordinary transfer relation, the signed discriminant and the value $i\operatorname{sgn}(a)$ of the central epsilon factor. Since $2$ has positive sign, the factors in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, (2.5.1) and Example 3.37 agree at this place. `realTransfer_lecture` gives (2.5.1) at $t=1$.

The map is invariant under inversion of the torus argument. Replacing $a$ by $ca$ multiplies the entire map by $\operatorname{sgn}(c)$, equivalently replacing $t$ by $ct$. Both identities follow on the entire ellipse by factoring the constants out of the smooth plane formula.

The ordinary, root-cover and auxiliary transfer relations on the corresponding tests are each equivalent to equality with this map on the torus. The root comparison uses $\lambda(a)^2=-1$, and the auxiliary comparison uses the stated $\chi$-data and parameter identity. `exists_realTransfer` provides compatible quotient measures at representative $-1$ for any pair of Haar measures.
