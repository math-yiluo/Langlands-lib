# Scaling the tables in the prescribed-slope trace

Let \(B\) and \(C\) be the Levi and test shapes. For a minimal double
coset representative, the restricted order shape in a Levi block consists
of the positive entries in the corresponding column of its table.

`orderSliceRepresentativesScale` identifies the minimal representatives
for \(B,C\) with the minimal representatives for \(rB,rC\) whose
restricted shapes all have parts divisible by \(r\), for \(r>0\).
In table coordinates the forward map multiplies each entry by \(r\).
Dividing each entry by \(r\) recovers the table with the original margins.

`cyclicInducedSlopeTableScaling` proves that this correspondence
multiplies each restricted shape by \(r\). The proof identifies the
indices of each restricted shape with the positive entries of the column
in increasing order. Multiplication by \(r\) preserves the index set, so
each new part is \(r\) times the original part in the same position.

The table description comes from Waldspurger, *Intégrales orbitales
tordues sur \(\mathrm{GL}(N)\) et corps locaux proches*, IV.3–IV.4.
The restriction to divisible entries is used in the trace calculation
in V.12.
