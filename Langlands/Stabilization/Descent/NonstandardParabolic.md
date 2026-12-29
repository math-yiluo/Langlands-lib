# Rational homothety in the Lie parabolic kernel

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.5.7 (5), pp. 701–702, pass from a parabolic kernel to an integral on
the Lie algebra of the radical. `NonstandardParabolicStatement` treats
the change of variables in this last expression, with $q=b^{-1}$ in
the notation of p. 702.

Let $F$ be a number field, $V$ a finite set of places and
$q\in\mathbf Q^\times$ a unit at every finite place outside $V$.
Use an $F$-subspace $M$ of the Lie algebra of a pinned group, and write
$M_{\rm nil}$ for its rational elements with nilpotent ambient adjoint
operator. Use $\mathbf A_F^n$ as additive coordinates for the radical
and let $\nu$ be any additive Haar measure there.

`Parabolic.Coordinates` supplies maps $Y_v(X,N)$ linear relative to
$F\to F_v$. In the application these are the local coordinates of
$\operatorname{Ad}(g^{-1})(X+N)$ at a fixed $g$. For finite $v$ outside
$V$ the images for $X\in M_{\rm nil}$ must be ad-nilpotent. At these
places `Parabolic.Level` supplies a subgroup $K_v$ and an additive
subgroup of the Lie algebra closed under the completed integers. For
ad-nilpotent $Y$, existence of an exponential of $Y$ in $K_v$ is
assumed equivalent to membership of $Y$ in this additive subgroup.
Only this property of the hyperspecial lattice is needed.

For a function $f$ on the product of Lie algebras over $V$, put
$$
 S_f(N)=\sum_{X\in M_{\rm nil}}
 f((Y_v(X,N))_{v\in V})\,
 {\bf 1}_{\{\exp Y_v(X,N)\in K_v\ \text{at all finite }v\notin V\}}.
$$
Multiplication by $q$ preserves $\nu$. For $f'(Y)=f(q^{-1}Y)$, the
series for $S_{f'}(qN)$ and $S_f(N)$ have equivalent summability and
equal sums. The functions $S_{f'}$ and $S_f$ have equivalent integrability
and equal integrals against $\nu$. The sums and integrals use Lean's
total operations `tsum` and `integral`. No convergence assertion for an
arbitrary $f$ is intended.

The statement applies to any coordinates satisfying these conditions.
It leaves the passage from the group kernel to the Lie integral, the
construction of the coordinates and the local lattice criterion as
separate inputs to the application.
