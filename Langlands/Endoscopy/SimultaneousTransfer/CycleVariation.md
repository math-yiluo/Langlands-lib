# Variation of the dual cycle in a relative transfer factor

The [bifactor](Bifactor.md) of Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.2.1–2, pp. 28–33, uses an inverse
pairing. This module gives a sufficient comparison of the complexes for
obtaining the [character shifts](RowSeparation.md) with that convention.
The comparison is a deduction from bilinearity, descent and adjointness.

Let $A$ be a commutative group scheme over a nonarchimedean local field
$F$. A `DualChange` supplies Galois and Weil complexes $X,Y$, a pairing
$P$, a map $j$ from $A(\bar F)$ into the degree-zero kernel of $X$ and a
dual cycle $z$ in $Y$. The map preserves the action and the regularity of
cochains. By `Weighted.KernelTorusMap.character`, restriction gives the
character $\psi([c])=P(j_*c,z)$ of $H^1(F,A)$ with locally constant
cocycles.

## Maps between the complexes

Write $(x_b,y_b)$ and $(x_r,y_r)$ for the cycles of the old and new
pairing terms. `Relates` requires maps of complexes

$$X_b\xleftarrow{p}X_r\xrightarrow{q}X,\qquad
  Y_b\xrightarrow{i}Y_r\xleftarrow{k}Y$$

with $p,i$ and $q,k$ adjoint for the pairings. On the Galois side the
images of $x_r$ must agree with $x_b$ and $j_*c$ respectively up to
boundaries, where $c$ represents the specified class. On the Weil side
$y_r k_*z$ must be a cycle agreeing with $i_*y_b$ up to a boundary. Its
cycle condition is explicit because the complexes can carry their own
regularity requirements.

`Relates.delta` first evaluates the pairing on $x_r$ and $i_*y_b$ by
adjointness and descent, and likewise on $x_r$ and $k_*z$. Multiplying
on the Weil side gives

$$P_b(x_b,y_b)=P_r(x_r,y_r)\psi([c]).$$

Thus the **inverse** pairing of $r$ is the inverse pairing of $b$ times
$\psi([c])$. `RowAt.ChangesBy` uses a common dual change and a homomorphism
$f:H^1(F,Z)\to H^1(F,A)$ from the full centralizer cohomology. It asks
for these maps point by point at the image class and for equality of the
relative root factors. The resulting shift is $\psi\circ f$.

## Projection to an enclosing torus

In characteristic zero, take $A$ to be the enclosing torus and $f$ the
map induced by inclusion. `Projects` requires a projection on the dual
side that kills the differential, is equivariant for the given Weil
action and sends $z$ to a specified fixed dual point. It includes the
fixed-point condition for the action and adjointness for the local Tate
pairing. `Weighted.descendedTate_restrict` then identifies the character
with that of this point. Applying the comparison from every starting row
at every fixed dual point proves `TateChanges.torusShifts`. Existence of
these comparison maps and rows is an input.
