# Auxiliary blocks after unramified extension

`LargeAuxiliary` records sufficient hypotheses for the standard local
identity at one integral regular parameter $b$. The block conditions come
from the splitting and cancellation in Halleck-Dubé, Lemmas 16.14–16.15,
pp. 154–155, for Theorem 16.6, p. 152. The restriction to large residue
fields is an internal consequence of the theorem
`RootInduction.LocalData.equation_of_large_stages` in `ScalarIdentity`.

Fix a bound $N$ and a positive modulus $m$ for this parameter. Consider
unramified extensions whose degree is one modulo each of $|\Gamma|$,
`diagramPeriod b.val` and $m$, with residue cardinality greater than $N$
and a regular split Cartan point at infinity. For each such extension,
`compare` requires a single simultaneous scalar diagram at the lifted
parameter, a partition of places, and auxiliary blocks satisfying
`Auxiliary.Compares` for that diagram. This includes compatibility under
restriction, the whole and removed comparisons at every Levi, and a
nonzero removed factor at the bottom. The choices may vary with the
extension. Integrality of the lifted parameter follows from
`UnramifiedStage.parameter_integral_iff`.

Given the face-model statement over the extension fields,
`LargeAuxiliary.equation` uses the normalized families in the diagram and
`Auxiliary.equation` to cancel the removed factor there. The resulting
equation at the lifted parameter is exactly the input for descent by
`equation_of_large_stages`. Finally `standard_of_large_auxiliary` applies
this argument to each parameter separately. No uniform bound on the
parameters or lower bound on the original residue cardinality is needed.
The module assumes the existence of the comparison data and the face models.
