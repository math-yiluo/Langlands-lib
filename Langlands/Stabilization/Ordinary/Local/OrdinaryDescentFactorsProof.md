# Orthogonal complements and the support of descent

`Langlands.Stabilization.Ordinary.Local.ordinaryDescentFactors` proves
[`OrdinaryDescentFactorsStatement`](OrdinaryDescentFactors.md).
For $U,W\subseteq V$, the intersection of their orthogonal complements
relative to $V$ is $(U+W)^\perp\cap V$. By orthogonal decomposition it
vanishes exactly when $U+W=V$. Apply this fact again to the relative
complements. Taking relative complements twice recovers $U$ and $W$,
so the direct sum criterion is unchanged under this operation.

Take $V=R^G$, $U=M^G$, and $W=L^G$ in the notation of the statement.
The relative complement of $U$ is $R^M$ because $G_0+M^G=M_0$.
The same argument gives $R^L$ for $W$. Now
`GMFamily.measureFactor_ne_zero_iff` applied to the latter two spaces
identifies nonvanishing with `DescentComplementary`. This proves the
first assertion. In the zero branch of `descentE` the numerator already
vanishes, proving the quotient formula in both cases.

Finally $L_0=G_0$ gives $L^G=0$. A nonzero ordinary factor would force
$M^G=R^G$. Adding $G_0$ back gives $M_0=R_0$, contradicting strict
inclusion. The quotient formula gives stable vanishing as well.
