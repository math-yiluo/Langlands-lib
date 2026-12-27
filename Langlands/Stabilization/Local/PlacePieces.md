# An almost compact factor at one finite place

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.1, p. 1226, introduce a cutoff at fixed height. In X.7.2,
p. 1228, each summand of the Levi test changes one factor to an almost
compact epsilon value, leaving compact constant terms at the other
places. `PlacePieces.Statement` treats the construction with one
distinguished finite place. It gives support and level properties used
in the analysis of X.7.3, pp. 1231–1232.

Use the group coordinate of the Levi as the group $G$ in the statement.
Identify the local chart group $H$ with $G(F_p)$ by a topological group
isomorphism $e$. Let $C$ be its locally constant height chart with values
in an additive group $Y$, and write $H_P$ for the adelic projected height.
Assume a map $\sigma:Y\to\mathcal A$ to the adelic height space satisfies
$$
 H_P(\iota_p(e z))=\sigma(C.\mathrm{height}(z)),\qquad
 \sigma^{-1}(B)\text{ is finite for every compact }B.
$$
Here $\iota_p$ inserts a point at $p$ and the identity elsewhere. The
properness condition encodes the required control of the local height
lattice. Its verification for a specific place in $V'$ is separate.

Take $g\in C.\mathrm{ac}$ and a compact adelic test $v$. The product is
$$
 u(a)=g(e^{-1}a_p)\,v(\iota_p(a_p)^{-1}a).
$$
The second argument is the complementary part of the adele. For the
summand on p. 1228 one uses representatives of the epsilon value and
constant terms. The assertion applies to any such local function with a
common compact open level and compact height slices.

Replace $g$ by its height-$y$ slice to obtain $w_y$. The statement gives
compact adelic tests $w_y$ summing pointwise to $u$, with a common compact
open finite left level. Their height supports lie in
$\sigma(y)+H_P(\operatorname{tsupp}v)$. These sets are compact and locally
finite, and have uniformly bounded volume for the model height measure.
Using `AlmostCompactStatement`, `AdelicCuts.Statement` and the stated
fibre input gives a `LeviPeak.Cut` for $u$ with smooth height cutoffs.
When $p\in V$ and $v$ has the unit outside $V$, all pieces and all the
chosen cuts have that same outside unit. The conclusion supplies no
derivative estimates or Fourier convergence on its own.
