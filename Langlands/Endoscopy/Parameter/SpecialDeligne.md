# The action on a special block

`specialLift` extends the uncentered block `Special.action χ n` with monodromy
`Special.raising ℂ n`. The construction is derived from the polynomial matrix
in `BlockRealization` and the coordinates in `WeilDeligne.SpecialBlocks`. Here
the sole copy of $\mathrm{SL}_2$ is the **Deligne** factor of the source, even
though the reused symmetric power is named `arthurHom` in its original module.

## Polynomial coefficients and the differential

Write $m=n-1$. On the monomials indexed by $0\le j\le m$ the symmetric power
matrix has $(i,j)$ entry given by the coefficient of $X^i$ in
$$
(s_{00}+s_{10}X)^{m-j}(s_{01}+s_{11}X)^j.
$$
Taking this coefficient first over the multivariate polynomial ring in the four
entries of $s$ proves regularity. For the upper root $u(z)$ the entry is
$\binom ji z^{j-i}$ for $j\ge i$ and zero for $j<i$. Its derivative at zero
is $j$ if $j=i+1$, and zero otherwise. The predicate `Coeff` packages the
regularity and derivative assertions, so they pass to sums and to multiplication
by constants.

`divided` sends $v$ to the vector with coordinate $i$ equal to $v_{m-i}/i!$.
The factorial identity $(i+1)!=(i+1)i!$ makes the above differential the unit
shift $Nv$ with $(Nv)_0=0$ and $(Nv)_k=v_{k-1}$ for $k>0$ in the original
coordinates. Conjugating by this basis change defines `specialAction`.
Expanding a linear functional in the divided coordinates extends `Coeff` to all
matrix coefficients of this action.

## Matching the graph

Put $a=\sqrt{\nu(w)}$ for the positive norm $\nu$. Multiply the action by the
scalar $a^m$ on the Weil factor. On $\operatorname{diag}(a,a^{-1})$ the
symmetric power contributes $a^{m-i}a^{-i}$ at coordinate $i$. The product is
$\nu(w)^{m-i}$, so the coordinate $k=m-i$ of the original block has weight
$\chi(w)^k$ whenever the complex value of $\nu$ is $\chi$. This gives
`specialLift_graph` with no bound on the image of the Weil group.
