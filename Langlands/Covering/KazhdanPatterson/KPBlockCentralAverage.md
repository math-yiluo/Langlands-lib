# Central Fourier averages on a fixed slice

Write $G$ for the archimedean general linear group of positive rank $n$ over a number field $K$. `kpLogScalar` is the scalar $z(t)$ with entry $\exp(t/[K:\mathbf Q])$ at every infinite place. `kpMeanLogDet` is the logarithm of the archimedean determinant norm divided by $n$. Thus $d(z(t)g)=t+d(g)$ by the log determinant formula on a single block.

For a smooth compact kernel $k$ the function `kpBlockCentralAverage` at $b\in\mathbf R$ is

$$
A_b k(g)=\int_{\mathbf R} k(z(t)g)\exp(\mathrm i tb)\,dt.
$$

The measure is Lebesgue measure in log idele norm. The positive sign corresponds to integrating $k(g)\pi(g)$ in the unitary representation. For a vector $w$ satisfying $\pi(z(t))w=\exp(\mathrm i tb)w$, `integratedKernel_eq_kpBlockCentralAverage` proves

$$
\pi(k)w=\int_{0\le d(g)\le 1} A_b k(g)\,\pi(g)w\,dm(g)
$$

with the original Haar measure $m$ in both integrated operators.

The underlying identity `kpIntegral_height_slab` works for any integrable Banach space valued function $F$ and measurable $z,d$ satisfying the displayed height law, with an s-finite left invariant measure. Multiply $F(g)$ by the indicator of $[d(g)-1,d(g)]$ in a variable $t$. The integral of the norm over $t$ is $\|F(g)\|$. The substitution $(t,g)\mapsto(t,z(t)g)$ preserves product measure by left invariance, so Fubini applies before and after this change of variables. The indicator now restricts $d(g)$ to $[0,1]$. For the representation formula apply the identity to $F(g)=k(g)\pi(g)w$ and commute the scalar past $g$.

`KPCompactInducingData.test_eq_of_average_eq` uses a left invariant finite test at the given level. Its integrated operator has fixed image. On an affine slice through $a$ parallel to the kernel of the block centre form the character on this image has frequency $b=\sum_i d_i a_i$ for the block sizes $d_i$. Hence equality of $A_b k$ and $A_b l$ implies equality of the two smoothed tests everywhere on the slice. This is a consequence of the action formula in `KPBlockScalarAction` and the integration identity above.
