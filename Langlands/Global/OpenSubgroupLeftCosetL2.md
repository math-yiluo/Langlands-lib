# Restriction to open-subgroup orbits on a left quotient

Let \(U\) be an open subgroup of \(G\), and equip \(\Gamma\backslash G\)
with a measure on the Borel sigma-algebra of the quotient topology.
For each \(x\in G\), `openSubgroupOrbitMeasure` is the measure comap along
the orbit map from the quotient of \(U\) by the stabilizer of \(\Gamma x\),
with its quotient Borel sigma-algebra. The orbit measure inherits finiteness
and positivity on nonempty open sets under the respective hypotheses on the
ambient measure.
If the ambient measure is right invariant, the orbit measure is right
invariant under \(U\). To see this, push the pullback measure onto the
orbit and use invariance of the orbit under right translation.

`openSubgroupOrbitPullback` is the resulting \(L^2\) restriction
contraction and intertwines the right actions of \(U\).
On a compact ambient quotient, the open orbit cover has a finite
subcover. If all the restrictions vanish, the class vanishes almost
everywhere on each member of this subcover and hence on the quotient.
