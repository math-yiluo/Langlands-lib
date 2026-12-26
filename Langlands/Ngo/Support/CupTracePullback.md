# Pullback of trace integrals on products

Ngô's cap product in *Le lemme fondamental pour les algèbres de Lie*, §7.4.2, uses the smooth trace along the action. With the group coordinate kept and the second coordinate changed to the action, this is integration in a product. `CupTracePullbackStatement` is a derived comparison of such integrals for different bases, obtained from normalized trace exchange, the projection formula and Künneth expansion.

Fix a separably closed field $K$ of positive characteristic different from $\ell$. Use the cup ring with $\overline{\mathbf Q}_\ell$ coefficients. Let $X$ be smooth proper of relative dimension $d$ over $K$, with a trivialization $t$ identifying the Tate source $\mathbf 1(d)[2d]$ with $\mathbf 1[2d]$. Let $Y,Z,B,C$ be separated schemes of finite type over $K$.

`IsProductIntegral` for $(p,q)\colon Z\to X\times Y$ and the additive map $I\colon H^*(Z)\to H^*(Y)$ requires the product square, smoothness of $X$ of dimension $d$, and smoothness of $q$ of dimension $d$ with $q$ proper. It requires a comparison of the Tate sources along $p$ satisfying `IsCupTraceComparison` and the integral identity `IsCupIntegral` for $q$ with the resulting trivialization transported from $t$. Use the same condition for $(u,v)\colon C\to X\times B$ and $J$, with the same $t$ and possibly different comparison of Tate sources.

For arbitrary $f\colon B\to Y$ and $g\colon C\to Z$ satisfying $p g=u$ and $q g=f v$, the conclusion for all total classes $x$ on $Z$ and $y$ on $B$ is

$$
J(g^*x\smile v^*y)=f^*(I(x))\smile y.
$$

The position of the second class matters in the graded ring. Taking $y=1$ gives compatibility of integration with pullback.
