# Compact representatives in the rational twisted kernel

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.1, pp. 1226–1227, use a compact cutoff equal to one at a
specified height $X$. In X.7.2, pp. 1228–1230, the almost compact Levi
test occurs on the geometric side and with Fourier coefficient at zero
on the spectral side. `HeightKernel.Statement` derives a common
locality result in the adelic chart. It uses the external phase of
X.5.1, p. 1206, with the Library's projected logarithmic height.

Write $A=G(\mathbb A)$, $\Gamma=G(F)$ inside $A$ and $H$ for the height
of `AdelicDiscreteModel`. The chart origin has height zero and the
automorphism $\theta$ preserves $H$. Let $h$ be a `LeviPeak.Cut`, with
compact tests $h_X(a)=b_X(H(a))h(a)$ for continuous compactly supported
$b_X$ satisfying $b_X(X)=1$. The underlying function $h$ is continuous.
On every compact rectangle in $A\times A$ only finitely many rational
elements can contribute to
$$
 K_h(x,y)=\sum_{r\in\Gamma}h(x^{-1}r\theta(y)),
$$
and $K_h$ is continuous. This uses the Library's `twistedKernel` before
any external character in the quotient trace. Each $r$ has height zero,
so on the diagonal one can replace $h$ by $h_0$.

Let a compact adelic test $f$ agree with $h$ on $H^{-1}(X)$. Whenever
$H(y)-H(x)=X$, $K_f(x,y)=K_h(x,y)$, and the kernel of the normalized
frequency test `P.B.test f.val p` is
$$
 d(\theta)^{-1}\mathbf e(-\langle X,p\rangle)K_h(x,y),
$$
where $d(\theta)$ denotes `centralDeterminant P.B.θa` and
$\mathbf e(t)=\exp(2\pi i t)$.

For any adelic $\delta$ of height $X$ and subgroup of its twisted
centralizer, the two functions give identical `weightedOrbit` integrands
on the left quotient. The factor is the given unitary $\omega(x)$,
with the integrand zero when the character does not descend. Thus the
raw orbital integrals for any common compatible Haar and quotient
measures agree. Equality of integrands transfers integrability whenever
known. No integrability or convergence of a global trace is inferred
from local finiteness alone.

Finally, given `HeightFibre.Statement` and the counted spectra for the
ambient action and the induction sources, every label has the same
normalized discrete coefficient at $X$ on $f$ as on $h_X$. This uses
the model's full coefficient, with its proper terms. The statement
concerns restriction of the tests and kernels, leaving the comparison
of the geometric and spectral expansions separate.
