# Passing from Hecke traces to fixed-vector models

`CountChart.cmHarrisKottwitzFixedVectorPowerTrace` proves the
[fixed-vector formula](HarrisTaylorCMKottwitzPowerTraceStatements.md)
when the representation has nonzero level invariants. It applies
`cmHarrisKottwitzFixedVectorPowerTrace_of_heckeTrace` to the
[projected trace theorem](HarrisTaylorCMKottwitzHeckeTraceProof.md).

The [reduction](HarrisTaylorCMKottwitzPowerTraceReduction.md) chooses one
isolating Hecke combination using `cmHarrisKottwitzIsolatingHeckeFunction`.
Its projections in each degree allow
`cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt` to replace the projected
trace by the trace on the multiplicity model. This uses the degreewise
fixed-vector comparisons in the at-place assertion.

Both the auxiliary and the prescribed chart clauses use that combination.
The integer and exceptional set are therefore chosen once. The auxiliary
prime can still avoid any finite set, and the chart clause retains the
polynomial at \(\theta\circ\mathrm{conj}\) and the geometric Frobenius at
\(v_\theta\) for every allowed coefficient place.

This is the fixed-space projection in R. Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), §1 pp. 655–657 and §5 pp. 661–663, expressed through
the tower's fixed-vector comparison.
