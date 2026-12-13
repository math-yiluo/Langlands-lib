# Growth of a quotient on strips in the right half-plane

`HasRightStripExponentialGrowth f` means that for each real $b$ there are
$C,K\ge0$ and $T$ such that $|f(s)|\le C\exp(K|\Im s|)$ whenever
$0\le\Re s\le b$ and $|\Im s|\ge T$.

Suppose $G$ is entire, nonzero at some point $s_0$, and has exponential
growth on all vertical strips. Let $H$ be analytic at each point of the closed
right half-plane. Assume that $GH$ has the growth above and $|H|\le1$ on the
imaginary axis. Then `rightQuotientStripGrowth` bounds $|H|$ on each strip
$0\le\Re s\le b$ by $\exp(M\exp(\varepsilon |\Im s|))$ for each
$\varepsilon>0$, with $M$ depending on the strip and the rate.
If $b>0$ and $|H|\le1$ also on the line $\Re s=b$, then
`norm_le_on_verticalStrip_of_rightQuotient` gives $|H|\le1$ on the strip.

The proof adapts the strip coordinates and Gaussian damping of
`CuspidalPairStripAnalysis`. The map
$$S(w)=s_0-\frac{i}{k}\log\frac{1+w}{1-w}$$
sends the disk into a strip of finite width. For small enough $0<k\le\varepsilon$,
each $s$ of the desired strip has a preimage satisfying
$(1-|w|)^{-1}\le4\exp(k|\Im(s-s_0)|)$. Multiplication by $\exp(s^2)$
bounds $G$ on the larger strip and $GH$ on its intersection with the right
half-plane, by exponential growth at large height and compactness elsewhere.
After a common scaling, `boundedHolomorphicQuotient_cutDisk` applies with
$p(w)=\Re S(w)$. The estimate at the preimage gives the first conclusion.
The second follows from the Phragmén–Lindelöf theorem with rate $\pi/(2b)$.
