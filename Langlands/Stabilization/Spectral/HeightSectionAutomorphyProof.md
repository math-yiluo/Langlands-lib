# Automorphy at a prescribed height by norm-one extension

`heightSectionAutomorphy` proves
[`HeightSectionAutomorphyStatement`](HeightSectionAutomorphy.md) for every
standard parabolic $P=MU$ and compact $K$ satisfying the stated hypotheses.
The key observation is that each normalized Levi slice of the height section
is the constant extension of an ordinary restriction from $M(\mathbb A)^1$.

## Translation to height $b$

Restriction of rational characters from $P$ to $M$ is bijective. Further
restriction to the split component of $M$ is injective with finite-index
image. Thus `logSection` in split torus coordinates gives a continuous lift
$s$ of the character logarithm with values in the positive split component.
Write
$$
  (T_x\psi)(g)=\delta_P(s(x))^{-1/2}\psi(s(x)g),\qquad
  f(g)=(T_{b-H_P(g)}\psi)(g).
$$
The second equality is `heightSection_eq` for this lift. For each fixed
$x$, `IsAutomorphicOn.unnormalizedAction` and closure under scalar
multiplication give automorphy of $T_x\psi$. Left translation by
$U(\mathbb A)M(F)$ preserves $H_P(g)$, so the same $x=b-H_P(g)$ works
at both points and gives left invariance of $f$.

Continuity follows from continuity of $s$, $H_P$, the modulus factor and
$\psi$. Maximal compactness makes the finite projection of $K$ open and
ensures its elements lift into $K$ with trivial infinite component.
Intersecting this projection with a finite level of $\psi$ gives a level
for $f$ by `heightSection_right`. Since $H_P$ is right $K$-invariant,
taking the height section is a linear map commuting with right translation
by $K_\infty$. The span of the translates of $f$ is therefore the image
of the finite-dimensional span for $\psi$.

## The normalized Levi slices

Suppose the matrix representation has positive size. Fix $k\in K$ and
write $m=a\,\pi(m)$ with $a$ in the positive split centre and $\pi(m)$
in the norm-one subgroup of $M(\mathbb A)$. Then
$$
  \delta_P(m)^{-1/2} f(mk)
  = f(\pi(m)k)
  = (T_b\psi)(\pi(m)k).
$$
For the first equality, `heightSection_equivariant` gives the
half-modulus covariance that cancels the contribution of $a$ in the
normalized slice. The normalizing factor on $\pi(m)$ is one. For the
second equality, $H_P(\pi(m)k)=0$ because $\pi(m)$ has trivial character
logarithm and $k\in K$.

The function $m\mapsto (T_b\psi)(mk)$ on the full Levi is automorphic by
`isAutomorphicFunctionOn_translatedLeviRestriction`. Its pullback along
$\pi$ is automorphic by
[`normOneAutomorphicExtension`](../../Global/AdelicNormOneAutomorphicExtension.md),
using the restricted closed matrix embedding and the compact inverse image
of $K$ in $M(\mathbb A)$. The displayed identity therefore gives exactly
the slice hypothesis of
[`parabolicSliceAutomorphyCriterion`](../../Global/AdelicParabolicSliceAutomorphyProof.md),
which proves automorphy of $f$ on the original quotient.

In matrix size zero the closed embedding forces $G(\mathbb A)$ to be
trivial. The constant bound $\lVert f(1)\rVert+1$ gives moderate growth,
and `isAutomorphicFunctionOn_of_subsingleton` finishes this case directly.
