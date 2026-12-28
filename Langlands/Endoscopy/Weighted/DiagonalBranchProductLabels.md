# Adding the specific class invariants of the listed branches

In the original chamber product a single character value may be compatible
with multiple degree-zero classes. To retain the individual local transports,
`branchListLabels` recurses on the list of exceptional places with a separate
head factor and its class map. The next head is the factor at the first
remaining exceptional place, equipped with `exceptionalClassMap` constructed
from the chosen branch there. In particular two equal local factors at
different places can use different maps.

`branchListLabels_cons` computes the resulting invariant as the sum of the
head invariant in the transported chamber labels and the invariant of the
remaining nonempty product. The empty tail uses just the head labels. These
rules follow from the product of class labels, whose coefficients multiply
by additivity of the common character.

`auxiliaryBranchLabels` starts with the split branch at infinity and its
own class map. `branchProductLabels` then takes the product with the labels
at the distinguished place using `distinguishedClass`. The formula
`branchProductLabels_inv` separates the distinguished invariant from the
auxiliary sum. All labels use the same degree kernel and inverse character,
and the density factor is the product of the local half-densities.
