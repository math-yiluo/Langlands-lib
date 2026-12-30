# Radial equation on the full relative coroot space

`CorootRadialStatement` extends the eigenrow equation of
`MaximalRadialStatement` to an arbitrary number of relative simple roots.
This is an internal step in estimating the discrete spectral contributions
at fixed radius. It combines the split height gradients of `HeightGradientStatement`
with the moving-height calculation for normalized constant terms.

Fix the induction data, including the compact $K$. There is one adapted
frame for all standard families. For a standard parabolic $Q$, assume
Iwasawa decomposition with $K$ at $Q$ and the minimal parabolic, and maximal
compactness on every Levi in the family. Write $B=\mathbb R^{\Delta_Q}$ for
the coefficient space of relative simple coroots and $L$ for `corootHeight`.
There is a basis $(v_j)_{j<d}$ of $B$, chosen independently of the finite
level and the eigenrow, with the following properties.

Let $\psi$ be the constant term along $Q$ of a representative of an eigenrow
at finite level $U$ with eigenvalue $s$. For each $b\in B$ put
$u_b=\operatorname{heightSection}(\psi,Lb)$. In `CorootHeightEquation`,
the sections are automorphic on $Q$ and split equivariant. For the slice
elliptic operator $A$ of the projected frame and every adelic point $g$,
$$
  (A u_b)(g)=s u_b(g)+\sum_{j<d}
   \left.\frac{d^2}{dt^2} u_{b+t v_j}(g)\right|_{t=0}.
$$
The sum is empty in relative rank zero. The basis absorbs the metric of
the projected height gradients, so that all second derivatives in this
formula have coefficient one.

Right periods in $U$ whose adelic images lie in $K$ remain periods of every
section. For $z=j(m)k$ with $m$ in the norm-one Levi, $j$ the Levi map and
$k\in K$, one has $u_b(z)=\sqrt{\delta(b)}\,\psi(x(b)z)$, with split
coordinate density $\delta$ and relative split point $x$. On every affine
line $b+tw$, in every complex submodule containing its sections,
`HasRadialFamily` gives exponential polynomials at each evaluation with
common finite rates and degree bound. These bounds may depend on the line.
