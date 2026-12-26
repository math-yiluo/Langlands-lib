# Transfer of the exponent-zero identities to the table

`initialSupported` proves [the table assertion](InitialSupported.md).
For the old-character restriction, a nonzero coefficient implies that the
induction is nonzero. Choose the compatible family data at the source and
apply `SinglePair.restrict` there. Forgetting family membership preserves
the code, parameter and all generator values. The multiplicity bound
comes from the same `SinglePair`, with a separate immediate argument for
zero induction.

At a member containing $(b,1)$, `InitialUnitaryStep.line` uses separation
in its family to obtain the repeated induction rule. Reduction passes to
the restricted spectrum by `JacquetTable.reducedInFamily`. Applying
`InitialZero.of_unitaryLine` there gives the required derivative since the
Jacquet operator acts on the same ambient classes. The module
[`InitialFamilyLinesProof`](InitialFamilyLinesProof.md) provides
`InitialUnitaryStep.line`, `JacquetTable.reducedInFamily` and the member
`JacquetTable.selfInFamily` of the family that represents $\sigma$, and
[`InitialUnitary`](InitialUnitary.md) proves `InitialZero.of_unitaryLine`.
If there are at least two copies of $(b,1)$, the one-step removal rule
`InitialUnitaryStep.remove` in the family of $\sigma$ gives a member $s$
of that family with $[\sigma]$ occurring in the family induction of $[s]$.
The two induction operators agree at $s$, so $[\sigma]$ occurs in $I[s]$.

Finally suppose $\sigma$ occurs over a discrete $t$ lacking $b$. Its
positive coefficient permits us to use the assumed packet comparison at
$t$. Apply [`initialIsolated`](InitialIsolatedProof.md) for the family
operator. The splitting transfers along the equality of the two induction
columns at $t$. For the derivative identity we also need an occurrence
inside the restricted spectrum with code equal to that of $\sigma$.
`SinglePair.restrict` supplies it from the positive coefficient. The
Jacquet identity at this code is therefore $F[\sigma]=[t]$ on the table.
