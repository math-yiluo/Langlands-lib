# Power traces and spherical support at every small level

`CountChart.cmHarrisKottwitzPowerTraceIdentity` proves the
[power-trace identity](HarrisTaylorCMKottwitzPowerTraceStatements.md)
by applying `cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace`
to the [fixed-vector theorem](HarrisTaylorCMKottwitzFixedVectorPowerTraceProof.md).
The [reduction](HarrisTaylorCMKottwitzPowerTraceReduction.md) splits on the
space of ordinary level invariants.

* With nonzero invariants, keep the signed integer and finite exceptional
  set of the fixed-vector formula. At a specified level splitting, the local
  component is spherical irreducible by
  `isSphericalIrreducible_of_fixedVectors_ne_bot`. This gives the support
  implication and excludes the non-spherical case.
* With zero invariants take \(a=0\) and \(S=\varnothing\).
  `cmHarrisKottwitzAtPlaceTrace_zero_of_fixedVectors_eq_bot` gives the trace
  formula for every polynomial, in particular \(1\) in the non-spherical
  case. Choose an auxiliary prime outside the given finite set and distinct
  from the coefficient prime. At any place above it, \(X-1\) has the required
  monicity, positive degree and nonzero constant term.

In both cases the frame condition uses \(\theta\circ\mathrm{conj}\) and
the trace uses geometric Frobenius at \(v_\theta\). The support implication
and vanishing follow the calculation around (5.5) and §6 in R. Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), pp. 662–664. The zero-space argument uses only
fixed vectors and elementary prime avoidance.
