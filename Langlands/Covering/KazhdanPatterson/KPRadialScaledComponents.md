# Radial globalization with a positive matching pair at any extra finite place

Over a totally complex number field containing a primitive $n$th root of unity, fix trace cover data in rank $r+1$, the indicated Haar measure at the complex field and continuous identifications of the finite completions with continuous inverses. Prescribe a finite family of components at distinct finite places, including at least one supercuspidal component. Choose any further finite place $w$.

`KPRadialScaledComponentsStatement` gives a cuspidal index with unitary central character, spherical at infinity, and local integral fixed vectors outside the enlarged family. It supplies real parameters and smooth compact kernels equal to the radial linear power kernels, with nonzero infinite operator trace for the initial kernel. The prescribed components occur up to the twists of `RealizedTwist`. At $w$ it gives a component occurring with trivial twist and having `HasPositivePair`. There is no tameness hypothesis at $w$.

## Derivation

`kpScaledCutoffs` pulls back the tests of `kpScaledTraceTest` along the equivalence of completions. Transport of the centralizer and compatible orbital measures preserves nonvanishing, while the homeomorphism controls the support. This works for every chosen identity neighborhood $W$ in the target group.

In `kpRadialScaledComponents` choose the local splitting at $w$ first. The diagonal formula for the finite place cocycle and the inverse norm residue pairing allow `kpScaledPowerMatch` to give $W$ before the global representation is chosen. Apply `kpRadialCutoffGlobalization` with this cutoff condition and use `kpRadialSpherical` for the infinite component. As in `KPRadialPositiveComponents`, transport the given components, realize the twists, and use `kpLastPlaceTorsion` to check trivial action of the scalar roots at the extra place. Transport the square-integrable representation there to the chosen completion. Its nonzero distribution on the cutoff remains nonzero under the change of coordinates and change of Haar measure. `kpScaledPositivePair` now applies with the original splitting and $W$.
