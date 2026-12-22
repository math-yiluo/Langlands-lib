# Maximal unitary parabolics in the rational chart

For a quadratic p-adic extension $E/F$, `singleLevi F E b i` uses the
stabilizer of the initial isotropic space of dimension $k=i+1$. Its Levi
coordinates are restriction to the first block and the middle block,
giving $\mathrm{GL}_k(E)\times U_{d-2k}(F)$ in the same signed convention.
They form a topological isomorphism by `Levi.continuousProductEquiv` and
the identification `singleEquiv` of a singleton family with its only
factor. The negative block label on these two blocks is respectively one
and zero. Thus the flag cocharacter at $t\in F^\times$ has coordinates
$(t I_k,1)$, with $t$ mapped into $E$. This proves the scalar field of
`dynamicModel`, whose three subgroup tests come from `UnitaryRationalChart`.

To distinguish the maximal types, `reflection` interchanges positions
$i$ and $i+1$ and their reversed positions for $i+1<n$. For $i+1=n$ it
interchanges $i$ and its reverse. The permutation respects reversal, so
its pinned lift belongs to the rational unitary group by
`ClassicalTits.Unitary.lift_mem`. Its nonzero entry in column $i$ crosses
the chosen cut. For each other cut, the permutation preserves membership
in the initial segment and, by reversal, in the final segment. Thus it
preserves that block label, and the lift is in the corresponding parabolic.

These points give the separation condition of `standardFlags`. The rank
computed in `UnitaryRationalChart` gives the root count bound, also for
rank zero. The standard flag construction now supplies the system
`parabolics` and its `rationalParabolics` realization with conjugated
maximal Levi coordinates through `coatomModels`.
