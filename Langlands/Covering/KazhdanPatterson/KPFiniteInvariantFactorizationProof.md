# Proof of smooth factorization preserving finite left symmetries

`kpFiniteInvariantFactorization` proves `KPFiniteInvariantFactorizationStatement`.
For the zero test take the empty sum. Otherwise choose $x$ with $f(x)\ne0$,
and let $K$ be the finite adelic left stabilizer of $f$. It is closed by
continuity of each evaluation at a translate. Every $k\in K$ has $kx$ in
the support of $f$, so $K$ lies in the compact image of the topological
support under $y\mapsto (yx^{-1})_{\mathrm{fin}}$. Thus $K$ is compact.

Apply `IsAdelicTestFunction.exists_eq_sum_convolution` to express $f$ as a
finite sum of convolutions $\varphi_i * \psi_i$. Intersect the open finite
adelic left subgroups for the $\varphi_i$ and restrict to $K$, giving an
open subgroup $N$ of finite index $m$. Choose representatives $r_c$ for
the left cosets in $K/N$. Set

$$
u_i(a)=m^{-1}\sum_c\varphi_i(r_c^{-1}a),\qquad
v_i(a)=\overline{\psi_i(a^{-1})}.
$$

The translate, finite sum, scalar multiplication, inversion and conjugation
operations preserve the test conditions. In particular, complex conjugation
acts by a continuous real-linear map on the smooth archimedean slices.
In `finite_average`, replacing $a$ by $ka$ reindexes the sum by
$c\mapsto k^{-1}c$ because changing a representative on the right by an
element of $N$ leaves its term unchanged.

For each $c$, evaluate the convolution formula at $r_c^{-1}g$. Its left
side is $f(g)$. Left Haar invariance allows the substitution
$a\mapsto r_c^{-1}a$ on the right. The second factor becomes
$\psi_i(a^{-1}g)=\overline{v_i(g^{-1}a)}$. In `average_pairing`, continuity
and compact support of the translated products justify integrating the
finite sum. Averaging the resulting identities proves the formula with
first factors $u_i$.
