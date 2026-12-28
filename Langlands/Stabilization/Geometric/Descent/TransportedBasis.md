# Orbit coordinates on transported unipotent distributions

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–12 and 14–16, describes Jordan decomposition with the ambiguity
of the unipotent label given by the local component action. This module
constructs a basis on the **span of the transported forms**. It uses
the full indicated unipotent families, including nonorbital elements.
It leaves identification with a prescribed ambient subspace separate.

## Independence

Write \(O(a)\) for a local orbit, \(E_a\) for a descendant form and
\(B_a\) for its transport. For matched tests \(f,t\), suppose
\[
 B_a(f)=\frac{1}{|O(a)|}\sum_{b\in O(a)} E_b(t).
\]
`orbitVector` selects a representative of each distinct orbit. If
transport is constant within each orbit, `orbitVector_eq` identifies
the selected vector with the transport of any of its members.

`independent_orbitVector` uses just the displayed identity, lifting
of every descendant test, finiteness of each orbit, the criterion
\(O(a)=O(b)\iff a\in O(b)\), and independence of the \(E_b\).
A finite relation among the selected transports gives a relation among
the averages on all descendant tests. The proof expands this relation
in finitely supported coordinates on the unipotent labels. By linear
independence these coordinates vanish. At the selected representative
of an orbit, the coordinate is its coefficient in the relation divided
by the orbit size. The representative belongs to its own orbit and
to no other, so the size is positive and that coefficient vanishes.

## Coordinates

`orbitBasis` takes the resulting basis of the span. In a finite
expansion \(\sum_{a\in L} c_a B_a\), `orbitBasis_repr` computes the
coordinate at \(O(b)\) as
\[
                   \sum_{a\in L\cap O(b)} c_a.
\]
Indeed, each basis vector has coordinate one at its own orbit and zero
elsewhere. The average normalizes the matched evaluation. There is no
second division by the size of the local orbit.

`independent_ordinary`, `ordinary_range` and `ordinary_repr` apply the
argument to ordinary germ transport with conjugation compatibility on
the specified component. `independent_stable`, `stable_range` and
`stable_repr` apply it to stable germ transport with stable compatibility
and surjectivity of the stable projection. In each case the range is
exactly `GermTransport.transported`. The stable coordinates here concern
local orbits. Passing to global orbits and determining the arithmetic
weights of the stable descent sum requires further input.
