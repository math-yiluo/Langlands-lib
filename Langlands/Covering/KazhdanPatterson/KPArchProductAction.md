# Product Haar measure and the integrated action

`KPArchRadial.ProductAssembly G B E` is a proper surjective group homomorphism
$q:G\times B\to E$. The intended factors are the archimedean and finite
parts of an adelic group. Allowing a compact kernel accommodates central
extensions where both factors contain the same coefficient group.

The two restrictions $q_\infty$ and $q_f$ commute and satisfy
$q_f(b)q_\infty(a)=q(a,b)$. For Haar measures $\mu,\nu,\eta$ on the three
groups, properness and surjectivity imply that the pushforward of
$\mu\times\nu$ is Haar. `scale` is its positive ratio to $\eta$.

Suppose $\rho$ is an isometric action with continuous orbits and a continuous
test $k$ on $E$ satisfies $k(q(a,b))=f(a)g(b)$ for integrable $f,g$.
`product_integral` pulls back the global integral along $q$. Integrability
on the product follows from isometry and the integrability of the tensor.
Fubini with $b$ on the outside and linearity of $\rho(q_f(b))$ then give

$$
\int_B g(b)\rho(q_f(b))\left(\int_G f(a)\rho(q_\infty(a))x\,d\mu(a)\right)d\nu(b)
=\operatorname{scale}\int_E k(y)\rho(y)x\,d\eta(y).
$$

`product_action` applies this calculation to a finite Hecke function and
an archimedean scaled power. It identifies their operator product with the
same multiple of any bounded operator realizing the global integral.
