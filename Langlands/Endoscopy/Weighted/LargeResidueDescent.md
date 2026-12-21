# Reduction to unramified extensions with a regular value at infinity

The existence of a regular split Cartan point over the residue field
can depend on its size. `PrimeDescent.UnramifiedStage.infinityCartan`
chooses such a point for a finite unramified extension $K/F$ whose
residue cardinality exceeds the number of absolute roots. Here $F$ has
prime characteristic $p$ and $p$ does not divide the Weyl group order.
The characteristic of $K$ is also $p$, so $p$ vanishes in its integer
ring and hence in its residue field. The Weyl group order is therefore
a unit there, and `InfinityCartan.nonempty` applies.

`RootInduction.LocalData.standard_of_large_residue` gives a conditional
reduction of `StandardLocalIdentity` for a fixed local datum $L$. Its two
inputs are the following.

* For a bound $N$, the standard identity holds on unramified stages with
  residue cardinality greater than $N$ given a regular Cartan point over
  the residue field. This is required for every upper local datum with
  the same induction, diagram and frame.
* With the ordinary family normalized and the Weyl group order invertible,
  the ordinary endoscopic character has equal values on corresponding
  classes of the canonical scalar diagrams in degrees congruent to one
  modulo both the quotient group order and the ordinary scalar period.

The reduction follows from the unramified scalar comparison and prime
descent. Fix an integral regular parameter $b$ and take the product of
$|\Gamma|$ and `diagramPeriod` at $b$ as the modulus for scalar lifts.
For each allowed stage the compatible scalar tower on its separable
closure is obtained by composition. `scalarDiagram_nonempty` supplies
the normalized upper families. The ordinary period divides the diagram
period, so the second input supplies the character equality needed to
convert the diagram to a `ScalarLift`.

When the upper residue cardinality exceeds the maximum of $N$ and the
number of roots, use the chosen regular value to invoke the first input.
The chamber, invariant frame and prime conditions are unchanged, and
`parameter_integral_iff` gives integrality of the lifted parameter.
`equation_of_scalar_lifts` now gives the equation over $F$. The argument
places no lower bound on the original residue cardinality.
