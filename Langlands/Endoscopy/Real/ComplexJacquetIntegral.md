# Jacquet integrals on the angular principal series of GL_{n+1}(ℂ)

The Whittaker functional used for the spectral phase is the Jacquet integral (H. Jacquet, *Fonctions de Whittaker associées aux groupes de Chevalley*, Bull. Soc. Math. France 95 (1967); N. Wallach, *Real Reductive Groups II*, §15.4):
$$\ell(f)=\int_{U}f(Ju)\,\overline{\psi(u)}\,du,\qquad \psi(u)=\psi_{\mathbb C}(u_{01}+u_{12}+\dots+u_{n-1,n}).$$
Here $U$ is the upper unipotent group of $G=\mathrm{GL}_{n+1}(\mathbb C)$ and $J$ is the signed antidiagonal `signedJ`. On the tempered axis the integral does not converge absolutely. This module therefore defines it through the flat section $f_s$ and the entire continuation in $s$ from the cone of absolute convergence. It proves that the continuation is unique, so the value at $s=0$ is well defined. The analytic input is stated as a target and is not proved here.

## Coordinates on U

- `UpperIndex N` is the set of positions $(i,j)$ with $i<j$.
- `unipotentMatrix x` is the upper unipotent matrix with entry $x_{ij}$ at $(i,j)$, $i<j$. `unipotentMatrix_isUpperTriangular` and `unipotentMatrix_det` (determinant $1$) are proved.
- `unipotentOf x` is the same matrix as an element of $G$. `unipotentOf_val` gives its matrix and `unipotentOf_mem` shows that it lies in the Library's `GeneralLinear.upperUnipotent`.
- `unipotentCharacter ψ x` is the Library's generic character `Whittaker.standardCharacter ψ n` at `unipotentOf x`, that is, $\psi(x_{01}+\dots+x_{n-1,n})$.

The integral is taken for `volume` on `UpperIndex (n+1) → ℂ`. This is the product of the Lebesgue (Euclidean area) measures $dx\,dy$ on the coordinates, which is a Haar measure on $U$. A different Haar measure multiplies $\ell$ by a positive constant and leaves the ratio $\ell(f)/\ell(\pi(J)f)$ unchanged.

## The flat section

- `trailingMinor j A` is the determinant of the last $j$ rows and columns of $A$. It is $0$ when $j>N$.
- `trailingHeight j g` is the real part of `trailingMinor j (g g*)`. If $g=\mathrm{diag}(a)\,u\,k$ with $u$ upper unipotent and $k\in U(N)$, then $gg^*=\mathrm{diag}(a)\,uu^*\,\mathrm{diag}(\bar a)$. Its trailing $j\times j$ minor is $|a_{N-j}|^2\cdots|a_{N-1}|^2$, because $uu^*$ has trailing minors $1$.
- `diagonalModulus i g` is the quotient `trailingHeight (N-i) g / trailingHeight (N-1-i) g`, that is, $|a_i|_{\mathbb C}=|a_i|^2$.
- `standardSection f s g` is $f(g)\prod_i|a_i(g)|_{\mathbb C}^{\,s_i}$ for $s\in\mathbb C^N$. It agrees with $f$ on $U(N)$. When $f$ is in the angular principal series of weights $m$, it is in the principal series of the characters $(z/|z|)^{m_i}|z|_{\mathbb C}^{s_i}$.

For $N=2$ and $g=J\,n(z)$ with $J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$, the moduli are $1/(1+|z|^2)$ and $1+|z|^2$. So $f_s(Jn(z))=f(Jn(z))\,(1+|z|^2)^{-(s_0-s_1)}$.

## The integral and its continuation

- `jacquetIntegrand ψ f s x` is $f_s(J\,u(x))\,\overline{\psi(u(x))}$.
- `jacquetIntegral ψ f s` is $\int f_s(J\,u(x))\,\overline{\psi(u(x))}\,dx$.
- `jacquetCone N` is the set of $s$ with $\mathrm{Re}(s_i-s_j)>0$ for all $i<j$. There the integral converges absolutely for every $f$ of the principal series: $f$ is bounded on $U(N)$, and $|f_s|$ is then dominated by a section of the real characters $|\cdot|_{\mathbb C}^{\mathrm{Re}\,s_i}$, which lie in the positive chamber. For $N=2$ the integrand is $O\big((1+|z|^2)^{-1-\mathrm{Re}(s_0-s_1)}\big)$. `isOpen_jacquetCone` and `jacquetCone_nonempty` (it contains $s_i=-i$) are proved.
- `IsJacquetContinuation ψ f F` says that $F$ is analytic on all of $\mathbb C^{n+1}$ and equals `jacquetIntegral ψ f s` on the cone.
- `IsJacquetContinuation.unique` (proved): two such continuations are equal. They agree on a nonempty open set, and $\mathbb C^{n+1}$ is connected (identity theorem, `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`).
- `jacquetFunctional ψ f` is $F(0)$ for a continuation $F$ chosen by `Classical.choose`, and $0$ when none exists. `jacquetFunctional_eq` (proved) shows that it equals $F(0)$ for every continuation $F$.

## Analytic input

- `psiC` is the Library's `Langlands.LocalFactor.Archimedean.complexStandardCharacter`, $\psi_{\mathbb C}(z)=\exp(2\pi i(z+\bar z))$.
- `IsJacquetFunctional ℓ` says that the $\psi_{\mathbb C}$-Whittaker functional $\ell$ (an element of the Library's `glFunctionals psiC n`) is $v\mapsto$ `jacquetFunctional psiC v` on the angular principal series.
- `JacquetFunctionalStatement` (a target, not proved here) states three things for all $n$ and $m$:
  - for every $f$ of the angular principal series and every $s$ in the cone, the integrand is integrable;
  - the integral has an entire continuation;
  - some $\psi_{\mathbb C}$-Whittaker functional is the Jacquet functional.

  This is Jacquet's theorem as presented by Wallach (§15.4), specialised to the flat sections of the angular principal series.
