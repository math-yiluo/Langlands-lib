# Convergence of the rescaled star orbit

`Good n q` requires nonsquare second parameter, nonzero slope $B(q)$ and regular semisimple $M(q)^n$. The filter `near n p` approaches $p$ within this set. For the pair `powerParam` of $M(q)^n$, the [affine power formula](KPRankTwoSlopeWeyl.md) gives second coordinate $B(q)^2 q_2$, using $q=(q_1,q_2)$. This is nonsquare on the good set. For $z=(t,v)$ let $s=R(t,v/B(q))$. The same formula gives `scaled_coord` and `scaled_eq`,

$$
 \operatorname{coord}(s^{-1}M(q)^n s)=z,\qquad
 s^{-1}M(q)^n s=R(z)^{-1}M(\operatorname{powerParam}(n,q))R(z).
$$

The right side has a limit as $q\to p$ and $z\to z_0$, even if $B(p)=0$. The powered matrix has nonzero determinant, so the companion at its parameter is continuous there.

For even $n$ and a nonsplit zero of the slope, [slope sign stability](KPRankTwoSlopeSign.md) gives $p_1=0$. Let $Y(q)$ be the continuous $n$th power lift of $M(q)$ and $Z=Y(p)$. Its projection is scalar. `tendsto_ratio` conjugates $Z^{-1}Y(q)$ by the section lift of $s$. Before conjugation the ratio tends to one. The projected conjugates converge by the preceding calculation and centrality downstairs. The [conjugate limit theorem](KPRankTwoConjugateLimit.md) gives convergence upstairs.

`starOrbit` conjugates the corrected star lift in the same way. To recover this from the ratio one must restore the conjugate of $Z$ and the star sign. The determinant correction at parameter zero is trivial. By [sign cancellation](KPRankTwoNonsplitSigns.md), the combined central factor is locally constant as $v$ tends to the nonzero second coordinate of $z_0$. Multiplying back by this fixed factor and $Z$ proves `tendsto_starOrbit`.
