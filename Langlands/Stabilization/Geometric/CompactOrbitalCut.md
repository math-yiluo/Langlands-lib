# Preserving orbital values while cutting off an almost compact factor

In the passage to products in Arthur, *A stable trace formula III*,
pp. 39–41, (3.11)–(3.12′), a single local factor can be almost compact.
For a product on the central height domain one wants to replace that factor
by a test compactly supported modulo the local central subgroup $Z$, without
changing the product or the orbital values at specified arguments. This
module proves the local step of this internal reduction.

`CompactOrbitalCut Z r o C` means that for every local test, every compact
set $K$ of local points and every finite set of orbital arguments, there
is a test in the subspace $C$ agreeing under function evaluation $r$ on
$ZK$, vanishing wherever the original function vanishes and agreeing under
orbital evaluation $o$ at those arguments. The condition permits the cut
to depend on the test, the compact set and the arguments.

`compactOrbitalCut_ac` proves the condition for `centralAc` and `acOrbital`
of `LocalWeightedLifts`. Here `compactPart` is the preimage of
`centralCompact`. In the height chart $D$ take the union $T$ of the heights
on $K$ and the heights of the specified arguments. It is finite by local
constancy and compactness. `saturatedCut` multiplies by the indicator of
the central saturation of $T$ in the height space. This preserves uniform
smoothness and equivariance. `saturatedCut_mem` bounds its support by the
central translates of the union of the original support on the finitely
many fibres in $T$. That union is compact by almost compactness.

For each $y$ in $T$, `centralCut_saturatedCut` proves equality of the
entire central component at $y$ before and after cutting. Applying the
specified elements of the geometric dual gives `acOrbital_saturatedCut`.
Thus this argument applies even at singular arguments with the given
description of their action. No density or regularity assertion about
those arguments is used.
