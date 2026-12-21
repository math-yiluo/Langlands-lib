# Orbital integrals on real and complex points

`Langlands.Endoscopy.Transfer.Archimedean.OrbitalStatement` states absolute convergence on the source and on the auxiliary group. It also gives a central translation law for the stable sum. The field is `RCLike`, in particular $\mathbb R$ or $\mathbb C$. The affine group schemes have the affine morphism and local finite type hypotheses displayed in the statement. Rational points have the evaluation topology and its Borel structure. For the group on which we take test functions we use a supplied real Lie group structure on these points, with finite dimensional model space. Smoothness means real smoothness even over $\mathbb C$.

## Source

In a rational chart for the twist $\alpha$, put $I_p=\{x\in G(F):x^{-1}p\alpha(x)=p\}$. `Measures` specifies an ambient Haar measure and, at each `SimultaneousTransfer.Regular` point, an `OrbitMeasure` for this full centralizer. This includes the two measures in the Weil formula on the subgroup and its left quotient. `SourceData` also requires connected reductivity, finite geometric outer order and a continuous character $\omega$. For a compactly supported smooth test $f$ (`Langlands.Analysis.ManifoldTestFunction`), `sourceOrbital` uses `Transfer.twistedOrbitalIntegral` from `Langlands.Endoscopy.Transfer.Orbital`. When $\omega|_{I_p}=1$ its value is

$$
\int_{I_p\backslash G(F)} \omega(x) f(x^{-1}p\alpha(x))\,d\dot x.
$$

Otherwise the integrand is defined to be zero. The first clause asserts integrability at every such regular point. The ordinary specialization has identity twist and trivial character.

## Stable sum upstairs

For `SimultaneousTransfer.Auxiliary` write $\pi:J\to H$ for the extension with induced central kernel $C$ and $\varphi$ for the twist upstairs. `StableData` gives measures on the $J$ side and a continuous character $\chi$ of $C(F)$. `auxiliaryTests` is the complex submodule of smooth $g$ on $J(F)$ satisfying

$$
g(cy)=\chi(c)^{-1}g(y),\qquad \pi(\{y:g(y)\ne0\})\subset K
$$

for some compact $K\subset H(F)$. For a finite transversal $R$ of the rational twisted classes in the geometric class of $p$ upstairs, `stableOrbitalIntegral` is

$$
 SO_{p,R}(g)=\sum_{r\in R}\int_{I_r\backslash J(F)}g(x^{-1}r\varphi(x))\,d\dot x.
$$

The second clause asserts integrability of each individual integrand. `StableData.Coherent` asks that if $q=cx^{-1}p\varphi(x)$ with $x$ rational, conjugation by $x^{-1}$ transports the subgroup measure at $p$ to that at $q$. Under this condition, if $q$ is geometrically conjugate to $cp$, the statement gives

$$
 SO_{q,T}(g)=\chi(c)^{-1}SO_{p,R}(g)
$$

for any transversals $R,T$ at $p,q$. Taking $c=1$ gives independence of the transversal. These clauses assume the transversals when forming sums and make no choice of measure transport between the two groups.

## Conventions and origin

Shelstad, *On geometric transfer in real twisted endoscopy*, §1, pp. 1922–1923 and §2, pp. 1924–1925, gives the real orbital integrals and the matching setting. We use the compact support convention modulo the auxiliary kernel and the positive power of the source character. The integration upstairs is significant here. Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §5.5, pp. 70–71, (5.5.1), also uses the full source stabilizer but describes the auxiliary quotient using lifts from downstairs. Shelstad §11, pp. 1977–1978 discusses transport and a determinant in the normalization of measures. The integrals here are raw, with no discriminant built in. The integrability and covariance statements in the Library's quotient formalism, and the formulation for complex points as real Lie groups, are derived from these conventions.
