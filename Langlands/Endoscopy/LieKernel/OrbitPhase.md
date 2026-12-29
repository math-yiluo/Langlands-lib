# Uniform phase shifts on an adjoint orbit

Let $F$ be a characteristic-zero nonarchimedean local field and $G$ a
connected reductive affine group scheme locally of finite type over $F$.
The purpose of `OrbitPhase.uniform_shift` is to make a compact group average
vanish far out on a fixed orbit. Write $V=\mathfrak g(F)$, use $g\cdot y$
for the adjoint action, and put $B=P.\mathrm{pairing}.\mathrm{form}$. For a
compact set $L$ of regular semisimple elements and any fixed $x\in V$, there
are a compact open subgroup $K\subset G(F)$ and a compact $C\subset V$ with
the following property. Given $z\in L$ and $y\in G(F)\cdot x$ outside $C$,
there exist $g\in K$ and $c\in\mathbb C$, $c\ne 1$, such that
$$
 \psi(B(z,gk\cdot y))=c\,\psi(B(z,k\cdot y)) \qquad(k\in K).
$$
The shift and the multiplier can depend on $z,y$. This is a direct argument
using the exponential chart from `WeylExpChart` and the characteristic
polynomial criterion from `CartanProper`.

## Rescaling and the orbit derivative

In `curves_shell` a faithful matrix realization gives a norm inducing the
original topology on $V$, as in `WeylConcrete`. Finite dimensionality makes
this a proper space. Pick $a\in F$ with $\lVert a\rVert>1$. The compact shell
$$
 S=\{w\mid \lVert a\rVert^{-1}\leq\lVert w\rVert\leq 1\}
$$
avoids zero. Given any punctured neighborhood $T$ of zero in $F$, all $y$
outside a compact ball admit $t\in T$ with $ty\in S$. Indeed, `shell` uses
`rescale_to_shell` to get a nonzero scalar with the required bounds, and
$\lVert t\rVert\leq 1/\lVert y\rVert$ for nonzero $y$.

For $u\in V$, evaluate the exponential chart at $tu$ to get $\gamma(t)$
tending to $1$. The map $(z',v)\mapsto \exp(v)^{-1}\cdot z'$ has strict
differential $(h,v)\mapsto h+[z,v]$ at $(z,0)$ by
`WeylExpChart.hasStrictFDerivAt_orbit`. In `slope` the strict derivative
estimate is applied to the two moving points $(z',tu)$ and $(z',0)$. Their
distance is $\lVert t\rVert\lVert u\rVert$, so after division we have
$$
 t^{-1}(\gamma(t)^{-1}\cdot z'-z')\longrightarrow [z,u]
 \qquad ((t,z')\longrightarrow(0,z),\ t\ne 0).
$$
In particular the neighborhood of $z$ does not have to shrink with $t$.

## The two cases on the shell

Fix $(z,w)\in L\times S$. When $w$ is outside the Cartan $\ker(\mathrm{ad}\,z)$,
there is a $u$ with $c=\psi(B([z,u],w))\ne 1$. Indeed, vanishing of
$B([z,v],w)$ for every $v$ would imply $[z,w]=0$ by
`OrbitMeasuresProof.form_skew` and nonsingularity. Rescale a $v$ giving a
nonzero value so this value becomes an argument where $\psi$ differs from
one. By invariance of $B$, the factor multiplying the phase for $k$ under
left translation by $\gamma(t)$ is
$$
 \psi\big(B(t^{-1}(\gamma(t)^{-1}\cdot z'-z'), k\cdot(ty))\big).
$$
The joint limit above and local constancy of the character of the pairing
make this factor equal to $c$ for $z'$ near $z$, $ty$ near $w$, $k$ near
$1$ and $t$ sufficiently small and nonzero. For every open subgroup inside
this identity neighborhood, $\gamma(t)$ itself also belongs to the subgroup
for all sufficiently small nonzero $t$. This proves `near_pair`.

If $w$ is in the Cartan, `CartanProper.eq_zero_of_coeff` and $w\ne0$ give
a nonzero coefficient $b(w)$ below the leading term of the characteristic
polynomial of an injective matrix differential. The coefficient is continuous
and for $y\in G(F)\cdot x$ satisfies $b(ty)=t^{n-i}b(x)$, with $i<n$ the
coefficient index and $n$ the matrix size. This tends to zero independently
of $y$. Hence $ty$ avoids a whole neighborhood of $w$ for small nonzero $t$
(`misses_cartan`).

Compact induction on $L\times S$ now gives a single identity neighborhood,
intersecting the neighborhoods on finite unions. Choose a compact open
subgroup inside it by van Dantzig's theorem. With this subgroup fixed, the
smallness conditions on $t$ have a common punctured neighborhood. Applying
the shell property to that neighborhood gives the required $C$.
