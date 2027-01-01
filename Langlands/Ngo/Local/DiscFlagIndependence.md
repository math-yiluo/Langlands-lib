# Independent directions under extension of coefficients

`Langlands.Ngo.Local.DiscFlagIndependenceStatement` concerns the Lie
lattice of the Iwahori subgroup used in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §3.7, pp. 46–47. The scalar extension assertion is a
derived linear algebra step towards bounding the dimension of a family
of fixed flags.

Let $G$ be split pinned over $k$ and use finite Lie coordinates $C$ of
size $n$. For an extension field $L/k$, put $O_L=L[[t]]$ and let
$i:O_L\hookrightarrow F$ be its fraction field map with compatible
$k$-algebra structure. Write $W_L$ for the positive Borel Lie subspace
in $L^n$ and $I_L\subset O_L^n$ for its inverse image under reduction.
Consider $s$ Lie vectors $z_l$ over $F$. Assume the classes of $C(z_l)$
in $F^n/i(I_L)$ are linearly independent over $L$, acting by constants.

There are $h\geq 0$ and vectors $y_l\in O_L^n$ with
$i(y_l)=i(t)^h C(z_l)$ such that for **every** field extension
$f:L\to M$ over $k$, the $M$-linear map $v:M^s\to O_M^n$ sending the
standard basis to the coefficient extensions of the $y_l$ satisfies
$$
v(b)=t^h x,\quad x\in I_M\quad\Longrightarrow\quad b=0.
$$
No separability or finite degree assumption on $f$ is needed. The same
power clears the poles before any extension is made.
