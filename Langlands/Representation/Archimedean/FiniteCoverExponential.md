# Exponential lifts through finite central covers

`IsFiniteCentralCover.isCoveringMap` applies the quotient covering criterion.
The map is open and surjective, and local homeomorphisms pull back discrete
fibers. The Lie algebra is a simply connected, locally path-connected real
vector space, so the exponential on the linear group has a unique continuous
lift with value one at zero.

On a line, write \(f(t)\) for the value of this lift at \(tX\). Both \(f(t)\)
and \(f(s)^{-1} f(s+t)\) lift \(t\mapsto\exp(tX)\) and take value one at zero.
Uniqueness gives the homomorphism law. It also identifies the restriction to
the line with the chosen `coverOneParameter`. Thus `coverExp` is continuous
in the Lie algebra variable and projects to the linear exponential. For
commuting \(X,Y\), the paths \(t\mapsto\widetilde{\exp}(t(X+Y))\) and
\(t\mapsto\widetilde{\exp}(tX)\widetilde{\exp}(tY)\) have the same projection
and starting value. This proves `coverExp_add_of_commute`.

The inverse and conjugation formulas also hold on the cover. The conjugation
formula follows by lifting the exponential of the adjoint-transformed line
and comparing it with the conjugated lift. For a compact Lie direction, the
full lift takes values in the preimage of the maximal compact subgroup.
Corestriction to that subgroup and uniqueness identify the lift with the
chosen compact one-parameter subgroup of `SmoothInduction`.

The covering projection is proper by the finite-kernel criterion. When the
base is Hausdorff, disjoint open sets separate points above distinct base
points, and evenly covered neighborhoods separate points in the same fiber.
The proof uses the covering-space lifting and uniqueness theorems and the
addition law for exponentials of commuting directions in `SplitComponent`.
