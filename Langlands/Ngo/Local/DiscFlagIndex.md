# An index bound for lattices in the adjoint representation

`Langlands.Ngo.Local.DiscFlagIndexStatement` gives an internal criterion
for bounding a lattice index by the local Lie defect. Its motivation is
the dimension problem for fixed flags in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §3.7, pp. 46–47, and the discriminant formula in
Proposition 3.7.5.

Fix an affine group scheme with split pinning over a field $k$ of good
characteristic, an action representing the adjoint action, and a
characteristic map. Let $K$ be an algebraically closed extension of $k$.
In finite Lie coordinates of size $n$ let $Y$ over $K[[t]]$ have
characteristic arc $a$ with nonzero discriminant. Assume the cameral
algebra of the extended arc $a_K$ is module finite, and let $x$ be a
geometric generic cameral lift with free orbit. Write $c$ for its
cameral conductor and $r$ for the rank of the character lattice.

Over any further field extension $\Omega/K$ put $O=\Omega[[t]]$ and
let $A$ be the tangent matrix of the adjoint representation at $Y$
with coefficients extended to $O$. Take $n=r+2N$, $h\ge 0$ and square
matrices $P,L,S$ of size $n$ over $O$. Assume that

* $S$ has unit determinant and $A^t S=-SA$,
* $\det(PL)$ divides $t^{hn+N}$,
* $P^t S A P$ is divisible by $t^{2h+1}$, and
* for every pair of $n\times r$ matrices $V,W$ over $O$ satisfying
  $APV=APW=0$, one has $(PW)^t S(PV)=t^{2h}D$ for an integral matrix
  $D$ with $\operatorname{rank}(D\bmod t)+c\le r$.

Then $O^n/L O^n$ is finite dimensional over $\Omega$ and its dimension
is at most `lieDefectDimension` of $a_K$. This quotient measures the
enlargement from $t^{-h}PL O^n$ to $t^{-h}P O^n$, since the determinant
condition forces $P$ to be injective. The use of $\Omega$ permits the
lattices to vary over a field extension while keeping the invariant arc
fixed. The statement assumes the pairing estimates and does not construct
such lattices from fixed flags.
