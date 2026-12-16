# Product measures and fundamental domains in triangular coordinates

The multiplication formulas for the null-vector stabilizer in `HermitianNullCoordinates` have a useful general form. `IsTriangularGroupChart` assumes a measurable bijection with measurable inverse from a group $N$ to $L\times P\times S$, where $L$ is a group and $P,S$ are additive abelian groups. The product in these coordinates is
\[
 (l,p,s)(m,q,t)=(lm,\ p+A(l,q),\ s+t+C(l,p,m,q)).
\]
No additivity of $A$ is assumed. The construction `triangularProductChart` pairs corresponding coordinates of two such groups.

`triangularGroupMeasure` transports the product of measures on the three factors to $N$. Assume the measures are s-finite, the additive measures are translation invariant and separate translations in the groups are measurable. Right invariance of the first measure gives right invariance of the transported measure. Left invariance follows from left invariance on $L$ and preservation of the measure on $P$ by $A(l,\cdot)$ for every $l$. Indeed, the last coordinate is translated for fixed earlier coordinates, and the middle coordinate is translated on the right and transformed by $A(l,\cdot)$ followed by translation on the left. Apply `MeasurePreserving.skew_product` twice. Measurability of the combined transformation follows by conjugating group translation by the chart.

Suppose a subgroup corresponds exactly to $\Delta\times\Lambda\times\Omega$ in coordinates. Given measurable exact transversals for these three subgroups, the preimage of their product is a fundamental domain for left translation. For each point, first choose the unique multiplier in $\Delta$. This determines the argument to reduce by $\Lambda$, and both choices together determine the argument to reduce by $\Omega$. The mass is the product of the three masses by `triangularGroupMeasure_box`, assuming s-finite measures on the last two factors.
