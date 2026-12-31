# Evaluating the transfer sum on the active adelic data

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, VI.5.4 and its remark (pp. 696–697), use a weighted transfer sum
for the class distribution. In the quasi-split inner case the maximal
term is the stable coefficient of the host itself. `MWTransfer.endoscopic`
writes this sum on the finite set `B.E V` that also indexes the adelic
comparison at level `V`.

`MWTransfer.Index` contains the indices of the geometric family and,
exactly in the quasi-split inner case, a singleton for the maximal datum.
The geometric family includes all the required data in the other cases.
`MWTransfer` requires a bijection onto the active adelic indices. For each
ordinary summand of the recursion it requires a common `MWDatum` (the
matrix datum with the realization of its two centres), an isomorphism
of the lower groups and a map reading adelic tests in the lower invariant
quotient. Matching adelic tests must satisfy the geometric regular orbital
rows in these coordinates. The maximal entry must have full dual group
and weight one. These are explicit compatibility assumptions on chosen
representatives. The equality of `MWDatum` is stronger than equivalence
of the underlying endoscopic data.

`MWTransfer.evaluate` uses the regular rows and stable determination to
identify the stable class of the lower test with the geometric transfer.
The chosen lift and the given test then differ by an element of the stable
kernel. Every stable lower coefficient kills that difference, so their
finite sum over corresponding classes can be evaluated on the given test.

`MWTransfer.endoscopic` reindexes the weighted sum along the bijection.
Equality of the two realizations gives equality of the MW weights. Apply
`evaluate` with `StableBelow` to all recursive terms. The extra index has
either one element, giving the host stable value on the original test, or
none. The result works for any weight function agreeing with `B.weight`.
It expands the endoscopic distribution independently of the equality
with the invariant distribution.
