# Proof of the comparison selection

`Langlands.Endoscopy.Tempered.criticalPairs` proves `CriticalPairsStatement`. Fix the sign presentation, regime, lifts and family. Specialize the enumeration result to the cardinality $r$ of the given index type. Specialize the product result to these same data, leaving only the component terms variable.

For the regular regime the count $q$ of doubles satisfies $1\le q\le r$. If $r=1$, use the first member of the doubled comparison. For Mok deduce $q=1$ and obtain an enumeration at these exact numerals. Otherwise $r\ge2$ and the elliptic pair applies. The unitary regular branches retain both the parity labels and the initial segment characterizing the doubles.

Off the singleton companion range, the opposite-type double has $r\ge2$ because its enumeration forces $r\ge1$. The triple always has $r\ge1$. Use the exceptional pair in both cases. For Mok the enumeration omits position zero in case two and verifies the triple at position zero in case three.

Finally, on the singleton companion range take the second member of the doubled pair. For Mok specialize the enumeration at $r=1$ and use the resulting label on the subtype of nonzero positions with `locV`. In each branch apply the corresponding part of `CriticalReadoutStatement` to the supplied product data. Retain the genericity proof when the Arthur conclusion calls for it.
