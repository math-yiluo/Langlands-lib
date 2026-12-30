# Inertia and the integral kernel pairing

`Langlands.Ngo.Local.DiscInertiaRankStatement` gives a rank estimate for
specialization on the geometric disc in the setting of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.7, pp. 46–47. It is an auxiliary
calculation for comparing the discriminant order with the conductor.

Let $G$ be split pinned over $k$ in good characteristic with the adjoint
action and characteristic map. Let $K$ be an algebraically closed extension,
$O=K[[t]]$, and $Y$ an integral Lie vector of characteristic $a$ with
nonzero discriminant. Choose a free geometric cameral lift $x$ of the arc
obtained from $a$ by extending the coefficients of invariants to $K$.
Write $r$ for the rank of the character lattice and $c_x$ for the conductor
of this lift. In any finite coordinate system of size $n$, let $A$ be the
matrix of the adjoint differential at $Y$.

* Over $K((t))$, the rank of $A$ plus $r$ equals $n$.
* If $H A=0$ and $A V=0$ over $O$, then
  $\operatorname{rank}_K((HV)\bmod t)+c_x\le r$.
  The rows of $H$ and the finitely many columns of $V$ can be arbitrary
  families of integral left and right kernel vectors.

The generic kernel comes from the torus. In the second assertion, the
reduced pairing is controlled by the inertia invariant directions in the
toral Lie algebra. The estimate concerns the reduction of a pairing over
$O$ and makes no assertion that integral kernels surject onto the kernels
of the special fibre.
