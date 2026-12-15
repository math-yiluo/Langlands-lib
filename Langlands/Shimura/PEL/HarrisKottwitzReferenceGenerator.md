# Compatible charts for the two orders of the reference lattice

Let $D$ be the completed prime-local order and $\Lambda$ the reference lattice. A `ReferenceGenerator` is a unit $b$ of the rational algebra over the local field with $\Lambda = D b$. The construction `referenceGenerator` takes the principal generator in a matrix chart adapted to $D$ and transports the unit back through the chart. The purpose is to keep the left action on the lattice and the geometric coordinates of right multiplication compatible.

The right order consists of those $x$ with $bxb^{-1}\in D$. Necessity follows by testing on $b$ and sufficiency follows by multiplication in $D$. When the specified level equals the hyperspecial level, `referenceRightOrder_eq` identifies this right order with the one defined by the level chart. Thus precomposing its matrix coordinates with $x\mapsto b^{-1}xb$ gives a chart for $D$. `ReferenceGenerator.completedChart` implements this by conjugating in each matrix factor.

After extension to the unramified coefficient field, multiplying by $b^{-1}$ on the right carries the span of the base lattice to the span of the completed order. The same right order argument gives `period_coordinates`, which identifies the period lattice with its right order by multiplying by $b^{-1}$ on the left.
