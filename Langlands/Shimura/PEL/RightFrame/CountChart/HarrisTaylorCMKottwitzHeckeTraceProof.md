# Projection onto an isolating Hecke datum

`CountChart.cmHarrisKottwitzHeckeTrace` proves the
[projected trace formula](HarrisTaylorCMKottwitzPowerTraceStatements.md)
for **every** isolating datum at a small level with nonzero invariants.
It applies `cmHarrisKottwitzHeckeTrace_of_heckeFrobeniusTrace` to
`CountChart.cmHarrisKottwitzHeckeFrobeniusTrace` at the given level, with the
same coefficient representation and derived categories.

The [projection argument](HarrisTaylorCMKottwitzPowerTraceReduction.md)
combines the comparison for the prescribed Hecke sum with spectral
isolation. The union of their exceptional sets works for all the chart
calculations. The signed integer comes from the full tower. Cancelling
the rank in the comparison leaves the Hasse factor in that normalization
and allows the integer to vanish.

The spherical test and the normalized lift both use
\(\theta^c=\theta\circ\mathrm{conj}\). The trace is taken at the original
place \(v_\theta\). Thus at the fixed split factors \((w,\bar w)\) with
multiplicities \((2,1)\), the local test uses determinant valuations
\((1,2)\) and the Frobenius place remains \(w\). The auxiliary clause uses
the same calculation after choosing a prime away from the specified finite
set and the coefficient prime, with a frame polynomial descended to \(K\).

The projection follows R. Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992), §1 pp. 655–657
and §5 pp. 661–663, especially (5.3)–(5.5). The statement page details the
frame convention and the full-tower normalization.
