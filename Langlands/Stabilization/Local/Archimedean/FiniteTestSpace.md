# A normed space of auxiliary tests of finite order

`FiniteTestSpaceStatement` supplies a normed model for the fixed-support
estimates in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. II, IX.8.7 (3), (10)–(11), printed pp. 1131 and 1134–1135
(PDF pp. 571 and 574–575). The geometric variable is in Euclidean torus
coordinates. For a prescribed support region $s$ and a natural number $a$,
`FiniteTestSpace s a` has a real normed space $B$ and an injective real
linear evaluation map. Its image consists exactly of complex-valued
functions on the whole coordinate space of class $C^a$, compactly supported
with closed support contained in $s$. In this model
$$
 \|b\|\le R\quad\Longleftrightarrow\quad
 \|D^j(\mathrm{eval}(b))(x)\|\le R\quad\text{for every }0\le j\le a
 \text{ and every }x
$$
for each nonnegative $R$. Derivatives are real Fréchet derivatives in
operator norm, including the value at order zero.

Such a model exists for every $s$. For compact $s$ in the regular domain
it realizes the uniform derivative control used when varying a test in (10).
For general $s$ this is a single norm. The convergence condition preceding
(3) additionally requires common compact support in the regular domain.
No completeness assertion is made.
