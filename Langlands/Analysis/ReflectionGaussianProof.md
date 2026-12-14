# Gaussian differentiation in reflection directions

`Langlands.Analysis.reflectionGaussian` proves `ReflectionGaussianStatement` for every
`IsReflectionList B L` and every complex number $z$. Write $m$ for the length of $L$,
$G(x)=\exp(zB(x,x))$ and $D_L$ for `directionWord L`. This operator agrees by definition
with `lineDerivWord L` on complex-valued functions.

## Expansion

The product rule and symmetry of $B$ give $D_{[v]}G(x)=2zB(v,x)G(x)$.
Induction on the word in `expansion` gives
$$
D_LG(x)=\left((2z)^m\prod_{v\in L} B(v,x)+r(x)\right)G(x).
$$
The private predicate `Below B n` builds expressions of degree less than $n$ from zero,
constants, sums, scalar multiples and multiplication by $B(w,\cdot)$. Directional
differentiation preserves this bound by the product rule. When a direction is prepended
to the word, the new remainder consists of the derivative of the old polynomial factor
and the old remainder multiplied by $2zB(v,\cdot)$. Both have degree below $m+1$.
The empty word starts with zero remainder. `Below.restrictLine` turns this bound into
a degree bound for an ordinary complex polynomial on each real affine line.

## Reflection at a point on one wall

Suppose $B(v,p)=0$ for exactly one listed normal $v$. Let $S$ be reflection across
this wall. It fixes $p$, preserves $B(x,x)$ and sends $v$ to $-v$. In `wall`, replace
each other direction $w$ by $B(w,p)w$. These vectors are distinct because the list has
at most one representative on each line. Since $B(Sw,p)=B(w,p)$, either choice of
representative $\pm Sw$ yields the same weighted vector $S(B(w,p)w)$. Thus $S$ permutes
the weighted list with $v$ removed.

`lineDerivWord_comp_affine` transports the derivatives through $S$ and
`lineDerivWord_perm` permits reordering them since $G$ is smooth. The weighted derivative
at $p$ equals its negative and hence vanishes. `word_scale` allows cancellation of the
nonzero product of the weights, giving $D_LG(p)=0$. The displayed product also vanishes
there, so nonvanishing of the exponential gives $r(p)=0$.

## Distinct zeros on a line

For a point $x$ off all walls, `generic_line` chooses $y$ nonorthogonal to every listed
normal and to every nonzero vector of the form
$$
B(v,x)w-B(w,x)v \qquad (v,w\in L).
$$
Such choices are dense by `dense_regular`, since the finitely many excluded hyperplanes
are closed with empty interior. For distinct $v,w$ the displayed vector is nonzero by
the condition on representatives. Consequently the parameters
$t_v=-B(v,x)/B(v,y)$ are distinct and $x+t_v y$ lies on exactly one wall.

In `vanish`, the restriction of $r$ to $x+ty$ therefore has $m$ distinct zeros and
degree less than $m$. The polynomial root bound forces it to be zero, giving $r(x)=0$
at $t=0$. Continuity extends this equality to every point. The proof never divides by
$z$, so it also covers $z=0$.
