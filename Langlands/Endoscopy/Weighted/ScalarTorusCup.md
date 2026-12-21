# Restricting a torus pairing through a common finite splitting field

Consider a tower $F\subset E\subset P$ with $P$ Galois over both bases,
geometric coefficient fields $K$ over $F$ and $L$ over $E$ containing
$P$, and commutative group schemes $T/F$ and $U/E$. `ScalarTorusCup`
combines an equivariant identification of the cocharacter lattices over $P$
with a homomorphism $\operatorname{Gal}(L/E)\to\operatorname{Gal}(K/F)$
compatible with restriction to $P$ and an equivariant map of geometric
points $T(K)\to U(L)$. It requires compatibility on a unit of $P$ evaluated
through a cocharacter over $P$, after extending the points to $K$ and $L$.

`cocycle` changes coefficients after pulling back a cocycle. `classMap`
sends locally constant classes to ordinary pointed cohomology. Equivariance
sends a change of representative to a change by the image of the same
point. The compatibility on units extends to every tensor by additivity
(`evaluation`). Applying this identity to the formulas for two splitting
maps identifies the actual inflated cocycles, so the maps commute on
cohomology with restriction of tensor cocycles (`splitting`).

Suppose $E/F$ is a finite extension of nonarchimedean local fields with
compatible valuations and continuous inclusion, $P$ is finite over $F$,
$K$ is a separable closure of $F$, and $L$ is a separable closure of both
bases with compatible towers. Suppose the two fixed dual characters agree
on the identified cocharacters over $P$ after extending them to the respective
closures. Take locally constant classes $y,y'$ such that the image of $y$
under `classMap` is the underlying class of $y'$.

* `value_over` assumes $U$ is a torus split by $P$. A lower pairing value
  $v$ witnessed over $P$ gives the upper pairing value $v^{[E:F]}$ over $P$.
  Use the upper splitting map and the restricted character, exponential
  boundary and cocycle. The cocycle has the correct class by `splitting`,
  and `ScalarCup.value` computes the power.
* `value` assumes both tori are split by $P$. The upper torsion character
  evaluated on the upper canonical class map at $y'$ is the degree power of
  the lower evaluation at $y$. Finite torus duality supplies a lower witness
  over $P$. The defining property of the canonical class maps identifies
  its value and the one obtained from `value_over` with the two evaluations.
