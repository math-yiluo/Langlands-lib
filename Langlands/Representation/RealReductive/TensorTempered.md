# Coefficients of tensor factors

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (*Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §2.5, TeX source lines 3194–3196; source
`agikms-2410-13504-v3-pdf`) write an irreducible tempered representation of a Levi subgroup
$M\cong\prod_i\mathrm{GL}_{n_i}(E)\times G_0$ as
$\tau_1\boxtimes\cdots\boxtimes\tau_m\boxtimes\pi_0$ with irreducible tempered
$\tau_i$ and $\pi_0$. This module proves the analytic part of the step from the temperedness
of the product to that of a factor: integrability of coefficients and unitarity pass from a
tensor product to its factors. Tensor products are described by `TensorRealization` (module
`Langlands.Representation.RealReductive.TensorRealization`), a multilinear map $\Phi$ on pure
tensors.

## Slice measures

Let $Z$ and $X$ be topological groups, $p:Z\to X$ a continuous homomorphism and $s:X\to Z$ a
continuous homomorphism with $p\circ s=\mathrm{id}$. Let $g:Z\to\mathbb C$ be continuous with
$g(s(x)z)=g(z)$ for all $x,z$. For a real number $c$ and a set $C\subseteq Z$,

* `weightSet p s g c C` is $S=\{z : c<|g(z)|,\ s(p(z))^{-1}z\in\operatorname{int}C\}$;
* `sliceMeasure p μ S` is the image of $\mu|_S$ under $p$, so that it gives a measurable
  $A\subseteq X$ the mass $\mu(p^{-1}A\cap S)$ (`sliceMeasure_apply`).

Results, for a Haar measure $\mu$ on $Z$:

* `isOpen_weightSet`: $S$ is open. `weightSet_mul`: $s(x)z\in S$ if and only if $z\in S$,
  because $p(s(x)z)=x\,p(z)$ and $g(s(x)z)=g(z)$. `one_mem_weightSet`: $1\in S$ when
  $c<|g(1)|$ and $C$ is a neighbourhood of $1$.
* `isMulLeftInvariant_sliceMeasure`: the slice measure is left invariant, since
  $p^{-1}(x_0A)\cap S=s(x_0)\,(p^{-1}A\cap S)$ and $\mu$ is left invariant.
* `sliceMeasure_lt_top`: compact sets have finite mass when $C$ is compact (and $X$ is
  Hausdorff), because $p^{-1}K\cap S$ lies in the compact image of $K\times C$ under
  $(x,k)\mapsto s(x)k$; every $z$ is $s(p(z))\cdot s(p(z))^{-1}z$.
* `sliceMeasure_open_pos`: nonempty open sets have positive mass when $c<|g(1)|$ and $C$ is a
  neighbourhood of $1$, since for $x\in U$ the point $s(x)$ lies in the open set
  $p^{-1}U\cap S$.
* `isHaarMeasure_sliceMeasure`: with $C$ a compact neighbourhood of $1$ and $c<|g(1)|$, the
  slice measure is a Haar measure on $X$.
* `memLp_sliceMeasure`: if $c>0$, $f:X\to\mathbb C$ is continuous and
  $z\mapsto f(p(z))\,g(z)$ lies in $L^q(\mu)$, then $f$ lies in $L^q$ of the slice measure,
  because $|f(p(z))|\le c^{-1}|f(p(z))\,g(z)|$ on $S$.
* `exists_isHaarMeasure_memLp` (for $Z$ locally compact and $X$ Hausdorff): if $g(1)\ne0$
  and $z\mapsto f(p(z))\,g(z)$ lies in $L^q(\mu)$, then $f$ lies in $L^q$ of some Haar
  measure on $X$; take $c=|g(1)|/2$ and a compact neighbourhood $C$ of $1$.
* `memLp_of_memLp_mul`: if moreover $X$ is locally compact and second countable, $f$ lies in
  $L^q(\nu)$ for every Haar measure $\nu$ on $X$. Two Haar measures on $X$ differ by a finite
  constant factor (Mathlib's `Measure.isMulLeftInvariant_eq_smul`).

The argument avoids uniqueness of Haar measure on $Z$ and on products: only uniqueness on $X$
is used.

## Tensor realizations

Let $R$ be a `TensorRealization π τ` of a representation $\pi$ of $\prod_i G_i$ with factors
$\tau_i$, and $\Phi$ its map on pure tensors.

* `inner_map_action`:
  $\langle\Phi(y),\pi(g)\Phi(z)\rangle=\prod_i\langle y_i,\tau_i(g_i)z_i\rangle$.
* `map_mem_kFiniteVectors`: let $K\le\prod_iG_i$ and $K_i\le G_i$ be subgroups with
  $k_i\in K_i$ for every $k\in K$. If every $y_i$ is $K_i$-finite then $\Phi(y)$ is
  $K$-finite (in the sense of the Library's `Langlands.Archimedean.kFiniteVectors`). With
  $V_i$ the finite-dimensional span of the $K_i$-orbit of $y_i$, the $K$-orbit of $\Phi(y)$
  lies in the range of the linear map $\bigotimes_iV_i\to H_\pi$ induced by $\Phi$, and
  $\bigotimes_iV_i$ is finite-dimensional.
* `inner_action_factor`: if $H_\pi\ne0$ and $\pi(1,\dots,h,\dots,1)$ (with $h$ in the slot
  $i$) preserves inner products, then $\tau_i(h)$ preserves inner products. On the slice
  through nonzero vectors $y_j$, $j\ne i$, inner products are multiplied by the nonzero
  number $\prod_{j\ne i}\langle y_j,y_j\rangle$, and the slice intertwines $\tau_i$ with
  $\pi$ restricted to the slot $i$. `isUnitary_factor`: the factors of a nonzero unitary
  $\pi$ are unitary.
* `memLp_coefficient_factor`: let $Z$ be a locally compact group with a continuous
  homomorphism $\varphi:Z\to\prod_jG_j$, $X$ a locally compact, second countable, Hausdorff
  group, $p:Z\to X$ continuous with a continuous section $s$, and $\psi:X\to G_i$ a
  homomorphism with $\varphi(z)_i=\psi(p(z))$ and $\varphi(s(x))_j=1$ for $j\ne i$. Fix
  $y_j\ne0$ for $j\ne i$, and let $y(v)$ denote $y$ with $v$ in the slot $i$. If
  $z\mapsto\langle\Phi(y(v)),\pi(\varphi(z))\Phi(y(w))\rangle$ lies in $L^q$ of a Haar measure
  on $Z$, then $x\mapsto\langle v,\tau_i(\psi(x))w\rangle$ lies in $L^q$ of every Haar
  measure on $X$. The coefficient is $f(p(z))\,g(z)$ with
  $f(x)=\langle v,\tau_i(\psi(x))w\rangle$ and
  $g(z)=\prod_{j\ne i}\langle y_j,\tau_j(\varphi(z)_j)y_j\rangle$; $g$ is invariant under
  left translation by $s(X)$ and $g(1)=\prod_{j\ne i}\|y_j\|^2\ne0$, so `memLp_of_memLp_mul`
  applies.

In the application to a Levi subgroup, $Z$ is the subgroup ${}^0M$ of the Levi, $X$ the
subgroup ${}^0\mathrm{GL}_{n_i}$ of the block, $p$ the projection to the block, $s$ the
inclusion of the block, and the $y_j$ nonzero $K_j$-finite vectors.
