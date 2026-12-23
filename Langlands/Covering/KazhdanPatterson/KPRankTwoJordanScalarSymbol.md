# Commutator of a lifted rational scalar

In the rank-two cover with twist zero, the image of a rational scalar is central in the linear group. Its chosen lift can fail to be central in the cover. To track this discrepancy in a Jordan orbital test, `jordanScalarSymbol C a` is the coefficient-valued character $B_a$ of the adèlic linear group with
\[
   [\sigma(aI),y]=i\bigl(B_a(P(y))\bigr).
\]
Here $P$ projects the cover, $i$ includes its coefficients, and $\sigma$ is the rational splitting. The order of the two elements in the commutator fixes the sign of the character.

The construction transports `CentralTwoCocycle.centralCommutatorCharacter` through the homeomorphism from restricted product coordinates to adèlic matrix coordinates. The cocycle formula for a commutator over commuting elements proves the displayed identity. Injectivity of $i$ identifies the kernel of $B_a$ with the elements whose lifts commute with the scalar lift. This gives three consequences.

* The rational splitting makes $B_a$ trivial on rational matrices.
* By `scalarLift_central_iff` and surjectivity of $P$, the character is identically one precisely when $a$ is an $n$th power in the number field.
* The scalar commutation theorem `scalar_commute_idelePower` places every matrix of $n$th-power determinant in the kernel.

Finally the projection is a surjective local homeomorphism, so its kernel is discrete. The continuous commutator map upstairs takes values in that kernel. Composing it with coefficient extraction followed by any function into a topological space is therefore continuous, and descent through $P$ gives `continuous_jordanScalarSymbol`. These statements are internal consequences of the cover geometry used in the Jordan calculation.
