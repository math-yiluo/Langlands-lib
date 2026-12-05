# Character distributions in the local coordinates of the Hecke fibre

Henniart and Herb use the completions at the distinguished place to read the
local traces in §§8.2 and 8.9–8.10 of *Automorphic induction for GL(n)
(over local non-archimedean fields)* (1995). The coordinates in
`CyclicInductionDiscreteSeriesFibreTraceIdentityStatement` allow independently
supplied local fields. This module compares the character distributions in
those coordinates and on the actual completions.

The upper completion is identified by the inverse of `ψ` followed by
`tensorUniqueCompletion`. Both maps are bicontinuous for the tensor module
topology. On the lower group, reindexing along `n + 1 = N` and applying
`φ⁻¹` entrywise give a continuous group equivalence. In both cases the
pulled-back action is the one used in the fibre statement. The proof pulls
back admissibility along the equivalence and applies the change of variables
for character distributions. It pushes forward the chosen Haar measure
and transports the test function by composition with the inverse
equivalence. The twisted trace uses the same endomorphism on both carriers.

When the lower cuspidal class has an `η`-determinant self-twist and the local
component is irreducible, `nonempty_localComponent_equiv_of_finiteOrderDeterminantTwist`
provides a local equivalence from the twist to the original action. Its
underlying map is nonzero. The determinant is unchanged by reindexing and
commutes with `φ⁻¹`. The prescribed value of the component of `η` therefore
turns the intertwining relation into the relation for `κ` in `IsKappaIntertwiner`.
