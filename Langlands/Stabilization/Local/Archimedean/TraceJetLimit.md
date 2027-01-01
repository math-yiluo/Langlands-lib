# Limits of integrated trace expansions

`TraceJetLimitStatement` isolates the sequential limit in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, IX.8.7 (3)–(4),
printed pp. 1131–1132 (PDF pp. 571–572). In (3), a sequence of smooth tests
approximates a test with finitely many continuous derivatives. The estimate
(4) is used there to obtain the uniform Cauchy condition for the coefficients.
Here we start at that condition and allow an arbitrary test type `T`.

For the smooth expansion `U.Solution P J u`, write $u_{n,i}=u(\varphi_n)_i$
on spectral plane $i$. Suppose for each plane and $0\le j\le m$ that the
sequence $D^j u_{n,i}$ is uniformly Cauchy in operator norm on the whole
plane (`U.CauchyJets`). The real derivatives use the normed coordinates
of `U`. Suppose also that $J(\varphi_n,f)\to L(f)$ for each $f$, the
character functions are integrable for the given plane measures, and only
finitely many are nonzero for each $f$.

Then there are bounded $C^m$ coefficients $v_i$, with uniform convergence
of $u_{n,i}$ and of every derivative through order $m$ to the corresponding
derivative of $v_i$ (`U.JetLimit`). Bounds and convergence are plane by plane.
The coefficients satisfy the same affine symmetry as `u` and
$$
 L(f)=\sum_i\int v_i(x)\,\chi_{f,i}(x)\,d\mu_i(x).
$$
This uses the bilinear pairing of `AffineSpectrum`, with no conjugation.
The factor in $v_i(x)=z_{g,i}v_{gi}(gx)$ is the inverse of the scalar $r$
for $g\sigma=r\sigma g$ in the convention explained in `AffineSpectrum`.

This result concerns a single approximating sequence. It does not assert
existence of the approximations, the estimate (4), or the discriminant
bound for the extension.
