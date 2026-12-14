# Local realization of a separable reduced characteristic polynomial

For a central simple algebra $A$ over a number field $F$, `localReducedCharpolyFiber A g v` is the type of elements in the completed algebra at the finite place $v$ whose reduced characteristic polynomial is the image of $g$.

Suppose $F$ is totally complex and $g$ is monic and separable of degree equal to the reduced degree of $A$. The theorem `exists_reducedCharpoly_of_local` proves that nonempty fibers at all nonsplit finite places suffice to realize $g$ as a reduced characteristic polynomial over $F$.

The proof combines the factor-field criterion of `ReducedCharpolyFromSplitFactors` with `numberFieldBrauerSplitting`. For each irreducible factor of $g$, adjoin a root and test splitting over this number field at every completion. The infinite completions are algebraically closed. At a finite place above a split completion, splitting persists by scalar extension. Above a nonsplit completion, the adjoined root is a simple root of the local reduced characteristic polynomial supplied by the fiber. The theorem `isSplit_baseChange_of_isRoot` now gives splitting. Scalar extension in towers identifies the two ways of completing the algebra. Thus every factor field splits $A$, which is precisely the remaining hypothesis of the factor-field criterion.
