# The spectral phase on the minimal U(N)-type

Let $\pi$ be the angular principal series of $\mathrm{GL}_{n+1}(\mathbb C)$ with strictly decreasing integral weights $m$. Let $T$ be the twisted intertwiner normalized by the Jacquet functional $\ell$ for $\psi_{\mathbb C}$ (modules `CompactTypeScalar` and `ComplexJacquetIntegral`). This module states the value of the scalar $c$ by which $S=\pi(J^{-1})T$ acts on the minimal $U(n+1)$-type:
$$c=(-i)^{E(m)},\qquad E(m)=\sum_{i<j}(m_i-m_j)=\sum_i(n-2i)\,m_i .$$
This is the spectral phase of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.4. The module states the formula together with two intermediate targets: the case $\mathrm{GL}_2(\mathbb C)$, and a factorization along a reduced expression of the longest Weyl element. It proves that these two targets imply the formula. It does not prove the targets themselves.

## Targets

- `CompactTypeScalarIs n m c` says: for every $\psi_{\mathbb C}$-Whittaker functional $\ell$ with `IsJacquetFunctional ℓ`, every $T$ in `WhittakerTwist (complexTwist (n+1)) (angularRepresentation (n+1) m) ℓ`, and every minimal-type vector $f_0$ (`IsMinimalTypeVector m f₀`), the operator $\pi(J^{-1})T$ acts on `minimalType f₀` by $c$ (`ActsOnMinimalTypeBy`).
- `CompactTypePhaseStatement`: for every $n$ and every strictly decreasing $m$, `CompactTypeScalarIs n m (spectralPhase m)`, where `spectralPhase m` is $(-i)^{E(m)}$.
- `RankOnePhaseStatement`: for integers $b<a$, `CompactTypeScalarIs 1 ![a, b] ((-I)^(a - b))`. This is the case $\mathrm{GL}_2(\mathbb C)$, of semisimple rank one, with weights $(a,b)$. Its inducing characters $(z/|z|)^a$ and $(z/|z|)^b$ factor through $z\mapsto z/|z|$, so the pair is a character of $U(1)\times U(1)$.
- `PhaseFactorizationStatement`: let $c_2(a,b)$ be any function with `CompactTypeScalarIs 1 ![a, b] (c₂ a b)` for all $b<a$. Then for strictly decreasing $m$ the scalar of $\mathrm{GL}_{n+1}(\mathbb C)$ is
  $$\prod_{(p,q)}c_2(m_p,m_q),$$
  where $(p,q)$ runs over the position pairs met along `longWord n` (`wordPairsFrom id (longWord n)`). By `wordPairs_longWord` these are all pairs $p<q\le n$, each once, so $m_p>m_q$ in every factor.

## A reduced expression of the longest element

The letter $i$ stands for the simple reflection $s_i=(i\ i{+}1)$ of the positions $0,1,2,\dots$.

- `cycleLetters j` is the word $s_js_{j-1}\cdots s_0$.
- `longWord k` is $(s_0)(s_1s_0)\cdots(s_{k-1}\cdots s_0)$, a reduced expression of the longest element of $S_{k+1}$, of length $k(k+1)/2$.
- `wordPerm σ w` is $\sigma$ composed with the product of the word $w$.
- `wordPairsFrom σ w` lists the pairs $(\tau(i),\tau(i+1))$, where $\tau$ is $\sigma$ times the product of the letters before $i$. These are the positive roots $\tau(\alpha_i)$, so for $\sigma=\mathrm{id}$ they are the inversions of the word.
- `extendWeights m k` is $m_k$ for $k\le n$ and $0$ beyond.

Proved facts:

- `wordPairsFrom_append` and `wordPerm_append`: behaviour under concatenation.
- `wordPairsFrom_cycleLetters`: along $s_j\cdots s_0$ the pairs are $(\sigma(i),\sigma(j{+}1))$ for $i=j,\dots,0$.
- `wordPerm_cycleLetters`: the closed form of the product of $s_j\cdots s_0$.
- `wordPerm_longWord`: the product of `longWord k` reverses $0,\dots,k$ and fixes larger positions.
- `wordPairs_longWord`: along `longWord k` the pairs are $(b-i,\,b+1)$ for $b<k$, $i\le b$.

## Proved reductions

- `phaseExponent_eq_longWord`: $E(m)$ is the sum of $m_p-m_q$ over the pairs of `longWord n`. The proof sums block by block: the block $s_k\cdots s_0$ contributes $\sum_{i\le k}(m_i-m_{k+1})$.
- `longWord_phase_prod`: the product of $(-i)^{m_p-m_q}$ over these pairs is `spectralPhase m`.
- `compactTypePhase_of_factorization`: `PhaseFactorizationStatement` and `RankOnePhaseStatement` imply `CompactTypePhaseStatement`. Take $c_2(a,b)=(-i)^{a-b}$ and apply `longWord_phase_prod`.
- `jacquetRatio f₀` is $\ell(f_0)/\ell(\pi(J)f_0)$ for the Jacquet functional $\ell$ = `jacquetFunctional psiC`.
- `scalar_eq_jacquetRatio`: if $\pi(J^{-1})T$ acts by $c$ on the minimal type, $\ell$ is the Jacquet functional, and $\ell(\pi(J)f_0)\neq0$, then $c$ = `jacquetRatio f₀`. This follows from `whittaker_eq_scalar_mul` at $v=f_0$.

## Mathematical origin of the targets

This section explains why the targets are expected to hold. None of it is proved in this module.

**The case $\mathrm{GL}_2(\mathbb C)$.** Take $J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$, $n(z)=\begin{pmatrix}1&z\\0&1\end{pmatrix}$, $r^2=1+|z|^2$ and $d=a-b>0$. Then
$$J\,n(z)=\mathrm{diag}(1/r,\,r)\;n(-\bar z)\;k,\qquad k=\begin{pmatrix}-\bar z/r&1/r\\-1/r&-z/r\end{pmatrix}\in SU(2).$$
The minimal-type vector of `AngularPrincipalSeries` is $f_0(k)=k_{00}^{\,d}\det(k)^b$ on $U(2)$. Hence, with $\Phi_d(z)=(1+|z|^2)^{-1-d/2}$,
$$f_0(Jn(z))=(-\bar z)^d\,\Phi_d(z),\qquad (\pi(J)f_0)(Jn(z))=(-1)^d\,\Phi_d(z),$$
and so
$$c=\frac{\int\bar z^{\,d}\,\Phi_d(z)\,\overline{\psi_{\mathbb C}(z)}\,dz}{\int\Phi_d(z)\,\overline{\psi_{\mathbb C}(z)}\,dz}.$$
The function $\bar z^d$ is a harmonic polynomial, so the Fourier transform of $\bar z^d\Phi_d$ is $(-i)^d$ times a Hankel transform of order $d$ (Stein–Weiss). The two Hankel integrals
$$\int_0^\infty J_\nu(ar)\,\frac{r^{\nu+1}}{(1+r^2)^{\mu+1}}\,dr=\frac{a^\mu K_{\nu-\mu}(a)}{2^\mu\,\Gamma(\mu+1)},\qquad \mu=\tfrac d2,\ \nu\in\{d,0\},$$
agree because $K_{d/2}=K_{-d/2}$. Hence $c=(-i)^d$. For $d=1$ this can be checked by hand. Integrating out $y=\mathrm{Im}\,z$ gives $\int(1+x^2+y^2)^{-3/2}dy=2/(1+x^2)$, and the odd part $-iy$ of $\bar z$ integrates to $0$. For $a>0$,
$$\int\frac{x\,e^{-iax}}{1+x^2}\,dx=-i\pi e^{-a}=-i\int\frac{e^{-iax}}{1+x^2}\,dx .$$

The same value comes from the Langlands–Shahidi side. Here $c=\mathrm{GK}(f_0)/C$, where:
- $\mathrm{GK}(f_0)$ is the Gindikin–Karpelevich integral of $f_0$ over the lower unipotent group, equal to $2\pi/d>0$ for Euclidean area;
- $C$ is the local coefficient, computed by Tate's local functional equation for $\mathbb C^\times$ as $(2\pi/d)\,i^d$.

Changing the Haar measure multiplies both by the same positive constant. Replacing $\psi_{\mathbb C}$ by $\psi_{\mathbb C}^{-1}$ replaces $c$ by $\bar c$.

**The factorization.** Write the normalized operator as
$$T=C^{-1}\,M(J)\circ A,\qquad Af=f\circ\theta,$$
where $M(J)$ is the standard intertwining operator for the longest Weyl element. The map $A$ preserves the Jacquet functional, because $\theta(J)=J$ and $\psi\circ\theta=\psi$ on the upper unipotent group. Evaluating $\pi(J^{-1})Tf_0$ at the identity gives $c=\mathrm{GK}(f_0)/C$. The Gindikin–Karpelevich integral is positive, because $f_0$ is positive on the lower unipotent group. There the $U(N)$-component of the Iwasawa decomposition has positive leading minors (Jacobi's complementary minor identity).

Both $\mathrm{GK}$ and the local coefficient $C$ are multiplicative along a reduced expression of the longest element. For the integral this is the Gindikin–Karpelevich formula; for $C$ it is Shahidi's multiplicativity of local coefficients. Each simple step is a $\mathrm{GL}_2(\mathbb C)$ computation for the pair of weights $(m_p,m_q)$, $p<q$, attached to the inverted root $e_p-e_q$. Their phases multiply to
$$\prod_{p<q}(-i)^{m_p-m_q}=(-i)^{E(m)}.$$
`PhaseFactorizationStatement` records this product structure, and `RankOnePhaseStatement` records the rank one value.

**Consistency.** `spectralPhase_sq` in `CompactTypeScalar` shows that $(-i)^{2E(m)}=(-1)^{n\sum_i m_i}$. This is the central character at $J^2=(-1)^n$, which `scalar_sq_eq_centralValue` forces on $c^2$. For the Jacquet integral itself (Jacquet 1967; Wallach, *Real Reductive Groups II*, §15.4) see `ComplexJacquetIntegral`.
