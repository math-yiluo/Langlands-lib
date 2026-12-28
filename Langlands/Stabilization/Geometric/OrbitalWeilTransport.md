# Transport of Haar normalizations from the original orbital lifts

The stable orbital products in Arthur, *A stable trace formula III*,
§3, pp. 39–41, involve both the lifts used for stable sums and the
local points used for products. This module derives a criterion for
comparing them at the original lifts.

For a subgroup \(D\) of \(H\) and \(x\in D\), `NormalizedAt` pushes
the measure on \(D_x\backslash D\) to \(H_x\backslash H\). It requires
the Weil formula there with ambient measure \(\mu\) and a bi-invariant
Haar measure on \(H_x\) whose image in \(H\) is \(\sigma\).

* On replacing \(x\) by \(tx\) for \(t\in D\) central in \(H\), both
  centralizers are unchanged. `NormalizedAt.central` transports the
  property across these two subgroup equalities for the same quotient
  measure.
* For \(g\in D\), moving the point to \(g^{-1}xg\) acts on quotient
  representatives by left translation by \(g^{-1}\). This commutes
  with inclusion. `NormalizedAt.move` uses transport of the Weil
  formula under conjugation to keep the ambient Haar measure fixed
  and push \(\sigma\) forward by \(b\mapsto g^{-1}bg\).

`HaarFamily` assigns a bi-invariant ambient Haar measure to each local
component and a sigma-finite measure in that component to each point.
These latter measures are required to transform by conjugation and
to stay fixed under the specified central translations. The condition
that they actually be centralizer images enters the Weil tests.
`At` uses their products in `NormalizedAt`, and `OnLifts` requires
this for the representatives of a given regular normalization.

`image_transport` commutes the local pushforwards with the finite
product. Combining the two transport laws proves `moved`, hence
`on_transported` for every admissible tuple. Given local reference
quotient measures satisfying `LocalAt` at the tuple entries,
`compatible` then gives `FactorChoice.WeilCompatible`. It needs the
local tests only at indices occurring in the allowed tuples. This
argument presupposes the Haar family and its compatibility with the
original regular lifts.
