# Normalization of twists in logarithmic coordinates

For a standard block parabolic $Q$ over the infinite adeles, let $D_i(q)$ be the normalized infinite determinant norm of diagonal block $i$. The pullback `kpInfiniteBlockModulus` of `infiniteLeviCharacter` is

$$
\delta(q)=\prod_{i<j}D_i(q)^{d_j}D_j(q)^{-d_i},
$$

where $d_i$ is the block size. `kpInfiniteInducingScalar` uses the scalar

$$
\prod_i \exp(i\,a_i\log D_i(q))\,\sqrt{\delta(q)}
$$

with one square root multiplying the whole product. The normalization here means this explicit pairwise character.

Write $s$ for the positive section of the logarithmic block height. `kpInfiniteBlockModulus_ker` proves triviality on its height kernel by showing that each $D_i$ is one. The half weight $r(t)=\sqrt{\delta(s(t))}$ is smooth since $\log\delta(s(t))$ is continuous additive and hence real linear. This gives `smooth_kpInfiniteBlockHalf` by exponentiating half the logarithm.

For $q=s(t)z$ with $z$ in the kernel, the section identity gives $\log D_i(q)=t_i$. Substituting $a_i=-2\pi\xi_i$ and summing the exponential arguments gives exactly $\exp(-2\pi i\langle t,\xi\rangle)r(t)$ by `kpInfiniteInducingScalar_split`.

`HasKPNormalizedBlockOrbits` assumes compact restrictions and right translation on a total set of vectors, with the above scalar times a parabolic action $\rho$ trivial on the section. The theorem `.fourier` restricts the covariance equation to $s(t)zk$ and uses $\rho(s(t)z)=\rho(z)$ to obtain `HasKPInfiniteBlockOrbits`. This is a conversion of compact models. Existence and unitarity of an induced representation are separate issues.
