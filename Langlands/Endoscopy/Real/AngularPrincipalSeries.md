# Angular principal series of GL_N(ℂ) and their minimal U(N)-type

This module sets up the tempered principal series of $G=\mathrm{GL}_N(\mathbb C)$ whose inducing characters are unitary and trivial on $\mathbb R_{>0}$. Their angular weights are integers $m=(m_0,\dots,m_{N-1})$. It also sets up the compact data the spectral phase uses: the compact highest vector, the minimal $U(N)$-type it generates, the signed antidiagonal $J$, and the involution $\theta$ of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.4.

## Inducing characters and the model

- `angularCharacter m z` from `AngularCharacter` is $(z/|z|)^m$ for $z\in\mathbb C^\times$ and $m\in\mathbb Z$.
- `angularPositionCharacter m i` is the angular character of weight $m_i$ at diagonal position $i<N$, and the trivial character past the end. This is the indexing that the Library's `Langlands.Archimedean.principalSeries` expects.
- `angularPrincipalSeries N m` is `principalSeries ℂ N (angularPositionCharacter m)`. It consists of the smooth functions $f$ on $G$ with
  $$f(\mathrm{diag}(a)\,u\,g)=\prod_i (a_i/|a_i|)^{m_i}\,|a_i|_{\mathbb C}^{(N-1)/2-i}\,f(g)$$
  for upper unipotent $u$. Here $|z|_{\mathbb C}=|z|^2$, so the factor $\delta_B^{1/2}$ of normalized induction is part of the model. This is the upper triangular model.
- `rightTranslate g f x = f (x * g)` is right translation; it is the Library's `Whittaker.rightTranslation`. `rightTranslate_mul` records that it is a homomorphism, and `rightTranslate_mem` that it preserves every principal series `principalSeries ℂ N χ`. Smoothness passes through right multiplication, and the left equivariance is unchanged.

## Compact highest vector and minimal type

- `leadingMinor j k` is the leading principal $j\times j$ minor $\Delta_j(k)$. It is $0$ when $j>N$.
- `highestExponent m j` is $m_j-m_{j+1}$ for $j+1<N$, and $m_{N-1}$ for $j=N-1$.
- `compactHighestVector m k` is
  $$\prod_{j<N}\Delta_{j+1}(k)^{\,m_j-m_{j+1}}\qquad(m_N=0).$$
  For $N=2$ it is $k_{00}^{\,m_0-m_1}\det(k)^{m_1}$.

  For $t$ diagonal unitary, $\Delta_j(tk)=t_0\cdots t_{j-1}\Delta_j(k)$, so this function transforms on the left under the diagonal torus of $U(N)$ by $\prod_i t_i^{m_i}$. This is the restriction of the inducing character. When $m$ is strictly decreasing the exponents $m_j-m_{j+1}$ ($j<N-1$) are positive. The function is then a matrix coefficient of the irreducible $U(N)$-representation of highest weight $m$. That representation is the minimal (Vogan lowest) $U(N)$-type of the principal series, and it occurs there with multiplicity one. This module records the definitions only; it does not prove these representation-theoretic facts.
- `IsMinimalTypeVector m f` says that $f$ lies in `angularPrincipalSeries N m` and that its restriction to `unitaryCompact ℂ N` is `compactHighestVector m`. By the Iwasawa decomposition $G=BU(N)$ such an $f$ is unique.
- `minimalType f` is the complex span of the right $U(N)$-translates of $f$.
  - `self_mem_minimalType`: $f$ lies in this span.
  - `minimalType_le`: the span lies in the principal series when $f$ does.
  - `rightTranslate_mem_minimalType`: the span is stable under right translation by $U(N)$.

## The signed antidiagonal and θ

- `signedJ N` is the Library's `signedAntidiagonalUnit N ℂ`, with $J_{k,N-1-k}=(-1)^k$ in zero-based indexing. For $N=2$ it is $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$.
- `complexTwist N` is the Library's `glTwist Complex.conjAe N`. It is $\theta(g)=J\,{}^t\bar g^{-1}J^{-1}$, as unfolded by `complexTwist_apply`. The following facts are proved:
  - `complexTwist_signedJ`, `complexTwist_signedJ_inv`: $\theta(J)=J$ and $\theta(J^{-1})=J^{-1}$.
  - `complexTwist_of_mem_unitaryCompact`: for $k\in U(N)$, ${}^t\bar k^{-1}=k$, hence $\theta(k)=JkJ^{-1}$.
  - `signedJ_mem_unitaryCompact`: $J\in U(N)$, since $J$ is real and $J^{t}J=1$.

## The central character

- `scalarUnit N z` is the scalar matrix $z\cdot 1$.
- `centralValue m z` is $\prod_i (z/|z|)^{m_i}$.
- `scalarUnit_mul_comm`: scalar matrices are central.
- `rightTranslate_scalarUnit`: for $|z|=1$ the scalar matrix $z\cdot1$ acts on `angularPrincipalSeries N m` by `centralValue m z`. The modulus factors are $1$ at such $z$.
- `signedJ_mul_self`: $J^2=(-1)^{N-1}\cdot 1$.
- `rightTranslate_signedJ_sq`: right translation by $J$ twice multiplies every vector of the principal series by
  $$\prod_i\big((-1)^{N-1}\big)^{m_i}=(-1)^{(N-1)\sum_i m_i}.$$
  This is the central-character value against which the square of the spectral phase is checked.
