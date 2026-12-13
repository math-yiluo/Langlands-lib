# A simultaneous cutoff for the square-class integrals

`Quadratic.cutoff` combines `square_integral` with the stabilization property of `exists_gauss`. Let $G,d$ satisfy the stable Gaussian integral formula for $\psi$ and additive Haar measure $dt$ with zero mass at zero. Given any compact set $B$, there is a compact open additive subgroup $S\supseteq B$ for which
\[
 \int_{t\ne 0,\ t^{-1}\in S}\psi(t^{-1})f(t)\,dt
 = c\sum_q G(a_q)\ell(a_q^{-1})
\]
whenever $|t|f(t)=\ell(t)$ on the units and $\ell(y^2t)=|y|^{-1}\ell(t)$. The common scalar $c$ is the product of $d$ and the scalar from `square_integral`. The representatives $a_q$ are `Quadratic.rep`.

Take $S$ to be a closed absolute-value ball of positive radius $R$ large enough to contain $B$ and all images $a_q K_{a_q}^2$ of the compact sets in the stabilization hypothesis. There are finitely many classes. The inverse image of $S$ under $y\mapsto a_q y^2$ is the ball $L_q$ of radius $\sqrt{R/|a_q|}$. These balls are compact open additive subgroups by compactness of bounded closed balls and the ultrametric inequality.

In `square_integral` take $g_q(y)=1_{L_q}(y)\psi(a_qy^2)\ell(a_q^{-1})$. It is continuous and integrable by compact openness. The required density identity follows by applying the power law to $y^{-1}$ and $a_q^{-1}$. Integrating each $g_q$ now gives $dG(a_q)\ell(a_q^{-1})$ because $K_{a_q}\subseteq L_q$.
