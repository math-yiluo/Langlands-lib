# The compact pair from the common test

`clozelCompactPairReduction` proves `ClozelCompactPairReductionStatement`.
Use the common test at `p = n`. For `U(n)` take the character of `ξK`
divided by the total mass of the specified unitary Haar measure, as in the
compact specialization of Clozel (1991), (3.19), printed p. 118.

* Positive rank is `m + 1`, including `m = 0`. By
  `trace_eq_modelHom_unitary`, the given differential, irreducibility and
  highest weight identify the character with the matrix trace of `modelHom`.
  This is continuous by `continuous_hwTwist` and continuity of evaluation on
  the product of units. Compact support follows since the maximal compact
  of `clozelCompactUnitary` is the entire group.
* Every such matrix is unitary, so its characteristic roots have norm one
  by `spectrum.norm_eq_one_of_unitary`. The nonelliptic clause is vacuous.
* For any supplied compatible measures apply the integral formula for the
  quotient to the constant function with value the normalized character at
  `γ`. On a coset represented by `x`, cyclicity of trace identifies the
  character at `x⁻¹ γ x` with that at `γ`. Thus the quotient average is the
  centralizer mass times the orbital integrand. The integral on the whole group
  cancels the positive finite Haar mass, leaving precisely the trace.

The factor `(-1)^(p(n-p)) / binom(n,p)` specializes to one. The association
clause therefore applies to the prescribed function without further scaling.
