# Local transfer for a lift of the power map

Let $R$ be a split simple algebra over a characteristic-zero nonarchimedean
local field $F$, equipped with coordinates $R\simeq\operatorname{End}_F(M)$.
Fix a semisimple unit $s$, a Haar measure on $R^\times$, and a central cover
with local splitting and kernel killed by $n$. Suppose $F$ has a primitive
$n$th root of unity, $n$ is nonzero in $F$, Mezo's first assumption holds
for $(n,r,c)$ and $\dim M\le r$. Let $p$ lift $z\mapsto z^n$ and be continuous
at $s$.

For every covering test $\varphi$, `kpCoverPowerGerm` obtains two algebra
tests $g,f$ satisfying `KPCoverPowerGerm`. In a neighborhood of $s$,
$g$ evaluated at a conjugate of $z^n$ equals $\varphi$ at the corresponding
conjugate of $p(z)$. Whenever $z^n$ is regular there, $z$ is regular and the
orbital integrals of $g$ at $z^n$ and $f$ at $z$ match with `kpLieDelta`
normalization and the identity on stabilizers. This compares Lie algebra
orbital integrals. The center point $s^n$ can be singular.

The argument uses the endomorphism coordinates only for algebraic steps.
`kpSplitCentralizer_induction` pulls back centralizer induction along the
coordinate isomorphism by taking inverse images of subalgebras. Centralizing
an idempotent commutes with this operation. Applying `KPEmbeddedDescent.step`
therefore gives descent between the two centralizers with their original
topologies. Separately, `kpInversePolynomialRoot` supplies a polynomial
correction in endomorphism coordinates. Transporting its evaluation back to
$R$ lets `KPInvariantSection.powerTranslate` give a section near $s^n$.
`KPInvariantSection.exists_test` produces $g$ and continuity at $s$ pulls the
resulting neighborhood back to the root. Finally `kpPowerSliceGerm_of_descent`
and `KPPowerSliceGerm.ambient` give $f$ and the normalized equality.
