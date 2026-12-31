# Proof of the archimedean trace criterion

`Langlands.Stabilization.Global.simpleTrace` proves `SimpleTraceStatement`.
Assume `SimpleInfinityStatement` and fix the charts, stable rows and
orbital pair with their `TraceComparison`. The proof constructs a
`SimpleSpectrum.Model` with the stable quotient `B.Stable` as its
common space.

## Realizing a source family

First take a finitely supported invariant source family with a full
Paley–Wiener estimate. Restricting to each Levi preserves the estimate
with the same constants, giving an element of the product of the Levi
spaces. By `WeylRows`, evaluating a Weyl translate at a point gives
the original value at an equivalent point. Invariance and
`PW.Levi.values_injective` therefore show that the element is fixed
by the Weyl action. The image property of the ordinary trace
model gives a test with this transform. The finite set of occupied
charts maps to a finite set of spectral types. The reverse inclusion
in `TraceModel.comparison` therefore gives a representative with
finitely many compact types and unchanged scalar evaluations. These
evaluations determine the Levi transforms. By `TraceComparison.contains`
the representative comes from a joint source test \(x\), so
`flatten` applied to the ordinary transform of `source x` recovers
the given family.

## Bounding the stable transform

For a joint target test \(y\), `TraceComparison.compact` bounds the
compact types of `target y`. The forward implication in
`StableModel.comparison` then bounds the spectral types of its
quotient class by a finite set. Since `StableRows.type_eq` assigns
one type to each chart, the union of the finite fibres over those
types contains the support of the stable transform.

On each chart `PW.AffineChange.full` preserves the full estimate
for each ordinary row under the prescribed affine change. Taking
the inverse image of the one-chart
Paley–Wiener submodule under evaluation at `target y` gives a
submodule containing all these rows. It therefore contains their
span and hence the prescribed stable row by `StableRows.row`.
Extend each occupied chart by zero and sum over the finite support.
The union of the full Paley–Wiener spaces over positive radii is
a submodule, so the sum has a single radius for the entire family
even when the individual radii differ.

## Lifting on all orbital rows

The parametrization covers all stable coordinates, so equality under
`StableRows.read` implies equality of the full stable transforms.
Injectivity of `N.Ψ` on the quotient gives separation. The comparison
supplies target invariance, the spectral identity with coefficient one
and the common evaluation on orbital rows. This completes the model.
Applying the lifting clause of `SimpleInfinityStatement` gives, for
each \(y\), a single \(x\) with \(O.\mathrm{transfer}(x) =
O.\mathrm{stable}(y)\) as functions on the entire row set.
