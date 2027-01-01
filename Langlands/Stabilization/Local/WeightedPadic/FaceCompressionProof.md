# Calculation on the face after choosing the base

Use the two successive level bounds of `faceEvaluation` for the outer
chart and the ambient test. Choose the evaluation maps for the two base
blocks and retain their trace identity. For each inner chamber $V$,
`DescentFace.chambers` supplies the ambient chamber $U=S\cup V$ and
the product of radicals. The same construction applies to the two bases
by the choice of ambient base. Equality of the parabolic charts preserves
these products. The common inclusions and twisted point maps in each
chamber system give `SameComposite` for both pairs. The compact subgroup
conditions follow from `DescentFace.compact` and `DescentFace.restrict`.

Extract the two pairs of fractions from `IsWeightBlock` at $U$ and $V$.
The target blocks are full fixed spaces at the same levels as the base
blocks, so the same level bounds give evaluation maps there as well.
Apply `faceIntertwining` in both directions. At every compact translate
write $q,q'$ for evaluation on the base and target, $J,O$ for the ambient
forward and opposite operators, and $A,D$ for their inner counterparts.
The shifts agree by equality of the realizations. Openness of the two
regular sets and continuity of the shift give, for all small $\ell$,
$$
q'J(\ell)=c A(\ell)q,\qquad qO(\ell)=c'D(\ell)q'.
$$
The same neighborhood works for every compact translate.

At zero the forward operators are invertible. Applying $A(0)$ and using
$c\ne 0$ proves compatibility of $J(0)^{-1}J(\ell)$ with the corresponding
inner ratio. In the products $OJ$ and $DA$ the two comparisons give a
single scale $c'c$. The products are units near zero by continuity and
regularity. On an input written as $O(\ell/2)J(\ell/2)y$, comparison
at zero and at the half shift gives compatibility for the product ratio
as well. Composing the ratios proves compatibility for the chamber
operators without requiring either evaluation map to be bijective.

The trace identity for the base blocks now gives equality of the two raw
traces. Intersect over the finite set of inner chambers. The resulting
germ gives the inner compressed value by `compares_of_raw` and
`hasWeight_of_compares`. By `leviWeights` the same germ has the ambient
face weight, so uniqueness in the inner arrangement gives the result.
