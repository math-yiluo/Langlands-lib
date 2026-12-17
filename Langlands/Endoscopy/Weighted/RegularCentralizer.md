# Restriction of component divisors to a Levi

`RegularCentralizerStatement` compares the two subgroup indices in
[the transfer sum](RegularSupport.md). Waldspurger, *Le lemme fondamental
pondéré tordu*, §2.4 p. 124, uses the index in the ambient full centralizer
of the rational points of the identity component. In §2.8 p. 127 the
connected centralizer for the matching element in the Levi is identified
with the ambient one. Applying Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.2.4 p. 35, to the Levi requires
the index inside the full Levi centralizer. The following elementary
comparison isolates the group theory in this change of ambient group.

## Statement

In a [twisted space](../TwistedSpace.md) for a group $G$, take a subgroup
$A$ with $M=Z_G(A)$. Take any finite family of points $\delta_r$ with
commutative full stabilizers $C_r=Z_G(\delta_r)$ containing $A$. Fix
$H_r\le C_r$. Then $C_r\le M$. Both $C_r$ and $H_r$ are recovered by
restricting them to $M$ and mapping back along $M\hookrightarrow G$.
Writing $C_r^M,H_r^M$ for those restrictions, one has
$$
 [C_r:H_r]=[C_r^M:H_r^M],\qquad
 \operatorname{transferredRegularSum}(B,\delta,H,\Delta,J)
   =\sum_r\frac{\Delta_r J_r}{[C_r^M:H_r^M]}.
$$
Indeed each element of $C_r$ commutes with $A$, and relative index is
preserved by injective homomorphisms. The formula allows an empty family.
It uses Mathlib's relative index, which is zero for infinite index, and
Lean's total division. The orbital application uses finite indices only.

In that application $A$ is a group of split torus points defining the Levi
and fixed by the twisted Levi elements. Strong regularity supplies the
commutativity condition on the full stabilizer. One takes for $H_r$ the
rational points of the connected algebraic centralizer. The statement
assumes the pointwise conditions just listed and compares the same $H_r$
in two groups. It does not identify algebraic identity components, choose
torus measures or account for the determinant in I.2.4.
