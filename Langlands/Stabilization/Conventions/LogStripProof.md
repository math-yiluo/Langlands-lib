# Evaluating the strip by slices of a rational fundamental domain

`logStripComparison` proves `LogStripStatement`. In `LogStrip.characters`,
the integral character basis sends every torsion element into a product
of copies of $\mathbb Z$, where it is zero. Its coordinate equivalence
therefore gives the bijection required for a basis modulo torsion.

`LogStrip.fibre` fixes a measurable transversal $T$ meeting each rational
orbit exactly once. Decompose an arbitrary adelic point $g=cy$ with $c$
positive central and $y$ norm-one using `intrinsicNormOneDecomposition`.
The set of norm-one $h$ with $gh\in T$ is the inverse image by left
translation by $y$ of the slice consisting of $u$ with $uc\in T$. The
translation preserves the norm-one measure. The rational subgroup lies
in the norm-one subgroup and pulls back there to the principal norm-one
subgroup. Hence `LeftCosetSpace.measure_subgroupSlice` computes the
slice mass as that of a fundamental domain in the norm-one group. This
is exactly the mass of `m.quotient`.

`LogStrip.on_region` applies this to the lifts from `AdelicVolume`.
The inverse image of $E$ under the height coordinates is measurable
and rationally invariant by the product formula, so
`IsFundamentalDomain.measure_set_eq` replaces the given domain by a
measurable exact transversal. Pull back along $(v,h)\mapsto s(v)h$
using the product prescription in `m`. The logarithms of $s(v)h$ have
coordinates $v$, so integrating first in $h$ gives the constant slice
mass on $E$ and zero off $E$. This yields the asserted product without
requiring the lift $s$ itself to be central.

The half-open unit box has volume one by `Real.volume_pi_Ico`. Apply the
result there to the basis and a domain in `IsCovolume`, and use the
triviality of character torsion. In `IsConnectedTamagawa` the resulting
real mass is positive, which excludes infinite extended mass. Substitution
of this mass in the order hypothesis finishes the proof.
