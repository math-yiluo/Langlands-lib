# Laplace decay along interval strips

`blockHeightParameter` acts on complex block parameters by the real matrix $T$, sending $s$ to the tuple with entries $\sum_i s_i T_{ij}$. This map is entire. For a `HeightIntervalChart`, `planeFrequency` repeats each imaginary centre in its block slots, applies this matrix and divides by $2\pi$ to match `shiftedHeightParameter`.

`blockHeightParameter_line` separates the real and imaginary parts on a complex line with transverse imaginary coordinate $w$. The real vector `stripRealPart` depends only on the real line coordinate. The frequency is the image of the full imaginary point $v=w+\operatorname{Im}(\zeta)u$ under `planeFrequency`.

Consequently `laplace_frequency_decay` applies `compactHeightLaplace_uniform_decay` to the compact image of the closed real segment. For every natural $p$, the transform of a smooth compactly supported profile multiplied in norm by $(1+\|\mathrm{planeFrequency}(v)\|)^p$ stays bounded uniformly in that strip. When the frequency map is injective, `laplace_strip_decay` obtains the same bound with $(1+\|v\|)^p$. A linear left inverse exists by injectivity and is continuous by finite dimensionality, so its operator norm gives the required comparison.
