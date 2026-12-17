# Classical Weil indices and evaluated epsilon factors

`Langlands.Endoscopy.Tempered.ClassicalWeilStatement` isolates the calculation
in AGIKMS, *Local intertwining relations and co-tempered A-packets*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5,
pp. 189–195. Its field is nonarchimedean local of characteristic zero.
Write $w(b)=\gamma(b\psi)$ for the Weil index of $x\mapsto\psi(bx^2)$, with
one nontrivial unitary additive character $\psi$ throughout. The quadratic
character attached to $a$ is $\eta_a(x)=(a,x)_F$.

## Coordinates and conventions

A `CartanLines` record gives the multiplicities $(r,s,c)$ of the coefficients
$1,a,a/2$ in $\beta(x,x)/2$, with $a\in F^\times$. The last coefficient is the
middle line in odd unitary dimension. Pages 191–192 give the following patterns.

| Block | $(r,s,c)$ |
| --- | --- |
| Split block of rank $n$ (symplectic or odd special orthogonal) | $(n,0,0)$ |
| Even special orthogonal of dimension $2(m+1)$ | $(m,1,0)$ |
| Unitary of dimension $n$ | $(\lfloor n/2\rfloor,\lfloor n/2\rfloor,n\bmod 2)$ |

`Coord` and `weights` append an arbitrary number of pairs $(1,-1)$ for the
hyperbolic summands of p. 190. `Endoscopic` records the rank splittings of
p. 193, with the same parameter in all unitary blocks. For positive even
orthogonal blocks the discriminant relation is $a/(bc)\in F^{\times 2}$ for
parameters $a,b,c$ of the ambient and two endoscopic blocks. An empty block
uses the split pattern of rank zero.

For a block $C$ put
$$
 G(C)=w(1)^r w(a)^s w(a/2)^c,\qquad E(C)=(w(1)/w(a))^{s+c}.
$$
These are `gammaProduct` and `epsilonProduct`. The latter uses the evaluated
formula $\epsilon(1/2,\eta_a,\psi)=w(1)/w(a)$ of p. 190 for every occurrence
of $\eta_a$ on the character lattice, including the middle line. The equality
of this value with a separately defined Tate epsilon factor is outside the
statement.

## Conclusion and hypotheses

First, the square of `epsilonValue` is $(a,-1)_F$ and is unchanged by replacing
$a$ by $a/2$. For an endoscopic triple $(C,C_1,C_2)$, assume continuous additive
coordinates realizing the indicated half diagonals for $\beta,\beta'$ on two
finite dimensional spaces. The second presentation uses the disjoint union of
the coordinates of $C_1$ and $C_2$. The statement evaluates the two actual
Weil indices as $G(C)$ and $G(C_1)G(C_2)$ and gives
$$
 \frac{\gamma(\beta,\psi)}{\gamma(\beta',\psi)}
 \frac{E(C)}{E(C_1)E(C_2)}=1.
$$
Applying this to Lie algebras requires constructing the presentations and
identifying the character lattice factors for the given datum.
