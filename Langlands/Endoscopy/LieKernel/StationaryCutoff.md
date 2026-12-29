# A radial Fourier cutoff

The common orbital integral of `StationaryTests` requires a compact open additive subgroup $L$ contained in a prescribed neighborhood of zero. For `orbital_sum` the cutoff on the orbit must depend only on the norm and equal one on a fixed ball of radius $K$. Both conditions can be imposed at once.

Take a small compact open ball $J$ inside the prescribed neighborhood. Its annihilator for the self-dual bicharacter $\psi(B(-,-))$ is compact. A closed ball $H$ of sufficiently large radius $R>K$ contains that annihilator. Put $L=H^\perp$. Double annihilation gives $L\subseteq J$ and $L^\perp=H$. All these balls are additive subgroups by the ultrametric inequality.

Thus the orbital test at frequency $ay$ is the product of the radial indicator of $H$ and the character $v\mapsto\psi(aB(v,y))$. Its integrability follows from `integrable_wave`. Applying `orbital_sum` in `common_integral` yields `reduce_to_sum`, with the two normalizing factors still visible. The frequency threshold comes from the orbital sum and is independent of the small subgroup chosen separately at each frequency.
