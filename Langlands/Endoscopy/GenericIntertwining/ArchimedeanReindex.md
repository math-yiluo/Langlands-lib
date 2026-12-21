# Meromorphic Weyl families on their own parameter spaces

The second operator of a Weyl product starts at the intermediate Levi.
Its regular domain therefore lies in a different split dual. This module
derives the common parameter description from the scalar meromorphic
tests in `ArchimedeanTests` and the integral product in
`ArchimedeanSimultaneous`.

## Changing the parameters

`IsMeromorphicOn.pullback_equiv` adapts the coordinate change argument
of `IsMeromorphicOn.comp_continuousLinearEquiv` in `CoordinateGluing`
to scalar functions on complex normed spaces. For a continuous linear
equivalence \(e:E\to F\), pull back the open dense domain, every connected
open neighborhood and its local numerator and denominator. The inverse
of \(e\) transports a point where the denominator is nonzero. Composition
of differentiable functions supplies holomorphy. In `Tested.pullback_equiv`
the test vectors and Hilbert functionals stay fixed, so each new scalar
test is exactly this pullback.

## Families and their products

`WeylLift.MeromorphicFamily` records a smooth intertwiner for each
parameter, a single regular domain, and meromorphy there for all
compact-finite tests in the picture based at \(x\) and its Weyl translate.
Values outside the domain play no role. The zero test already implies
that the domain is open and dense. `FromIntegral` requires agreement
on all smooth inputs with the absolute integral wherever the regular
domain meets the interior of scalar weight integrability.

Under the measure law, finiteness on compact sets and the opposite
representative hypothesis, `MeromorphicFamily.unique` obtains a nonempty
open inversion cone of absolute convergence. The integrals agree there
on the two regular domains. The scalar identity theorem gives equality
on compact-finite inputs throughout the overlap.

For successive lifts \(a,b\) and a product chart \(p\) with final lift
\(w\), `Product.joinFamily` has domain
\[
  U_A\cap a_{\mathrm{par}}^{-1}(U_B).
\]
It applies \(A(\nu)\), then \(B(a_{\mathrm{par}}\nu)\), then the
zero-Levi correction `p.align`. Admissibility at the intermediate and
final stages gives the finite expansions used in `Product.join_meromorphic`.
With the measure laws, opposite representatives, absence of cancellation
and measure preservation of the chart, `Product.eq_join_continuations`
applies the simultaneous convergence theorem to three families satisfying
`FromIntegral`. It identifies the product with the direct family on
compact-finite inputs on their common regular domain. The argument assumes
the individual continuations and does not establish regularity at a
parameter excluded from that domain.
