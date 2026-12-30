# Projection by a function on simultaneous classes

This module gives an equivalent formulation of the raw projection in Arthur, *A stable trace formula I*, §2, (2.4) and (2.6), suited to grouping the terms as in *A stable trace formula II*, §1. Fix a label $e$, the quotient $q$, levels $K$ and a raw family $f$. Write $I$ for `SimultaneousClass.atLabel q e K`.

`ClassValues` requires the function $a$ on $I$ to take the value $f(y,m)r$ for every measured representative $y$ with orbital ratio $r$ at measure $m$. When each class admits such a representative, this function exists uniquely exactly when the product is independent of the representative and measure. The proof chooses one representative per class for existence, then evaluates at those representatives for uniqueness.

`ClassProjection` requires the set $I$ to be finite, a measured representative in each class, vanishing of the raw value on measured rows at zero source weight, and the existence of class values satisfying

$$ C.a_{\rm ell}(e) = \sum_{c\in I} |U_c|^{-1} a(c). $$

Here $U_c$ is the stabilizer among central units. `projection_iff_classes` proves equivalence to `RawInvariant.Projection`. From the single expansion criterion one gets finite measured classes and the unique class values. Conversely finite measured classes give an expansion with prescribed raw entries. In both directions `ClassValues.sum_eq` transports the sum along the bijection `enumeration`, using the unit order of each class. `ClassValues.fibreMass_eq` gives the same formula restricted to a rational semisimple class $d$, retaining precisely those $c$ with `c.val.project = d.val`.
