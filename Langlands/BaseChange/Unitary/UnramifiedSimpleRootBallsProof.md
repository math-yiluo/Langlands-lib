# Heights and volumes of integral balls in simple relative root groups

`unramifiedSimpleRootBalls` proves `UnramifiedSimpleRootBalls` for every rational Borel and root model. For any representative $n$ of a simple reflection, it gives a natural number $d(x)$ on the intertwining radical. There is a factorization $n^{-1}x=p\kappa$ with $p$ in the Borel and $\kappa$ hyperspecial, and the valuation of the torus projection of $p$ is $d(x)$ times the indexed coroot. With integral points of the radical assigned mass one, the measurable balls have volumes

$$\mu\{x:d(x)\le m\}=r^m h^{\lfloor m/2\rfloor},\qquad r=q_{\rm root},\quad h=q_{\rm half}.$$

The reference is W. Casselman, *The unramified principal series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), 387–406, §1, pp. 389–392, especially p. 390, (10) and (12)–(15), and §3, Lemma 3.2, pp. 398–399. The proof on p. 399 uses decreasing opposite-root shells. Here the positive-root balls increase from the integral subgroup. The two-step expansion uses the reciprocal of the contracting modulus, and the single intermediate step accounts for parity. The integral model and orbit arguments below derive the required filtration properties within the Library.

## Indices and the two-step action

Write $a$ for the indexed root and $b$ for the base of its ray, so $a=b$ in the reduced case and $a=2b$ otherwise. `SimpleRootBallRay` chooses a regular cocharacter $\nu$ defining the Borel with $\langle a,\nu\rangle=2$ and identifies the radical with the root group for $b$. For $w$ the simple reflection, every positive multiple of $b$ occurring as a root pairs positively with both $\nu$ and $w(-\nu)$. By completeness of the root list and the signs of the reflected roots, its indexed root must be $a$. Hence the pairing of the multiple with $\nu$ is at most two (`bound_multiple`).

Thus the ray for $a$ has only its own weight of dimension $f$, the degree in the root datum. In the multipliable case the ray for $b$ has the disjoint weight spaces for $b$ and $2b$, of dimensions $2f$ and $f$. `powers` evaluates the powers of $q$ from these dimensions. With `SimpleRootBallIndex` this gives reduction indices $r$ on the indexed root group and $rh$ on the radical. By `exists_haar_step` the inverse of conjugation $C$ by $\nu(\pi)$ scales Haar measure on the radical by $r^2h$.

## From factorizations to balls

Let $K$ be the integral subgroup of the radical and $N$ its first congruence subgroup. The integral split torus extension gives $C(K)\subseteq N$, contraction in the inverse direction on integral opposite points, and the integral cell near the identity. Iterates of every radical point eventually enter $K$.

`primitive_factor` gives a height-zero factorization with integral opposite factor on $K\setminus N$. For the first odd shell, `exists_long_map` scales integral indexed root points by $\pi^{-1}$ and gives height one on primitive points with opposite factor reducing to the identity. The scaling identity uses descent along the squaring map and works also in residue characteristic two. In `of_geometry` these scaled points represent all $r$ integral cosets in $C^{-1}(N)$ by the two index computations and Haar scaling. The cell factorization extends the height-one calculation across each nontrivial coset.

Starting with $B_0=K$ and $B_1=C^{-1}(N)$, put $B_{m+2}=C^{-1}(B_m)$. Conjugating the primitive factorization gives the second shell. The reflection formula increases the height by two on subsequent inverse steps. `SimpleRootBallRecursion` takes $d(x)$ to be the least ball index containing $x$. Its measurable sublevel sets are the $B_m$, of initial masses $1,r$ and successive two-step ratio $r^2h$, proving the formula.
