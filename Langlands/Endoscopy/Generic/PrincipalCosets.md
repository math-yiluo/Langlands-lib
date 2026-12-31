# Regular comparison from finite equations at shifted indices

`PrincipalCosetsStatement` combines [the shift of orbital rows](RayShift.md)
with [the finite criterion for simultaneous matching](TailCosets.md).
It adapts the argument of [PrincipalRayStatement](PrincipalRay.md) to the
common root factor in [SignedGeometricRows](SignedGeometricRows.md) and
[StableRescaling](StableRescaling.md). A match for the transformed tests
will be used only at the index where the two row formulas are evaluated.

## Germs and group evaluations

Let $X,Y$ be finite-dimensional spaces over a nonarchimedean local field
$F$, with continuous actions of locally compact, $\sigma$-compact
nonarchimedean groups $H,L$ commuting with scalars. Take character germs
$D,E$ with `InvariantFiber` for the indicated invariant maps. Their
regular degrees have the same codimension $r$ and their regular labels
are finite. For $s\in F^\times$ with $s^{2n}\to0$ and $|s|_F<1$ in the
Haar modulus, assume `RegularSlices` for the measured orbital rows $A,B$
with weights $\Delta,1$ respectively.

Let $U,V$ carry tests to tests on topological spaces $G,W$. For each
$i\in I$, take evaluations $T_i,Z_i$ on the latter tests such that
$T_i(f)=Z_i(h)$ for all $i$ implies the required relation $M(f,h)$.
This permits a projection on the target side to be included in $V$.
Denote regular dilation in the two degrees by $R_X,R_Y$. Fix units $t_l$,
indices $\alpha_{nl}$, factors $b_i\in\mathbb C$, phases $c,\gamma,\Delta_i$
of modulus one and $d>0$. Write $q(u)=|u|_F^{-2r}$. For all sufficiently
large $n$, with $u=t_l s^n$ and $i=\alpha_{nl}$, assume

$$
 cd\,q(u)A(x)=b_i T_i(U(R_X(u)x)),\qquad
 b_i Z_i(V(R_Y(u)y))=q(u)B(y).
$$

Each identity holds eventually in $l$ for each fixed test. The two Lie
rows are fixed across the shifts. There is no cancellation of $b_i$.

## Finite matching hypothesis and conclusion

Put $X_l=U\circ R_X(t_l)$ and $Y_l=V\circ R_Y(t_l)$. Assume eventual
linearity of $T_i\circ X_l$ and $Z_i\circ Y_l$, simultaneously in $i$ for
each fixed linear combination. Take linear operators $R,S$ on the two
Lie test spaces. Impose `TailCosets` for the following comparisons.

* `none` compares $T_i(X_l x)$ with $Z_i(Y_l y)$ for every $i$.
* `some n` compares $T_{\alpha_{nl}}(X_l(\gamma R x))$ with
  $Z_{\alpha_{nl}}(Y_l(S y))$. This row is repeated for all $i$.

Thus for each source coset indicator there is a fixed finite list of
target coset indicators. For each finite family of comparisons, beyond a
common threshold every finite set of the indicated equations admits one
coefficient vector on that list, even across different levels. These
finite systems and the orbital identities are hypotheses.

The conclusion is `RegularChart.Transfers` for the charts $X_l,Y_l$ with
regular distributions $D_i\circ R,E_j\circ S$. Every $x$ admits a single
$y$ with $M(X_l x,Y_l y)$ eventually and

$$
 \sum_j E_j(S y)=c\gamma d\sum_i\Delta_i D_i(R x).
$$
