# Compact germ comparison for primitive principal units

`CyclicInductionPrincipalGermsStatement` gives the principal-unit case of
Waldspurger (1991), VIII.1, in multiplication coordinates. Let $F$ and $K$
be finite extensions of $\mathbb Q_p$ in one universe with $[K:F]<p$.
For each unramified Galois intermediate extension $E/F$ of degree $r$,
take a cyclic generator, a continuous character with kernel the norm
subgroup, integral bases for $E/F$ and $K/E$, and a unit eigenvector
with eigenvalue $(-1)^{[K:E](r-1)}$. Suppose $z$ is a principal unit
of $K$ generating $K/F$ and the restriction of its multiplication matrix
is regular semisimple. With volume one on both standard maximal compact
subgroups, matching centralizer Haar pushforwards and compatible quotient
measures, the slope-zero germs with scaling units one satisfy
$\Delta g_F(\beta)=g_E(\beta)$ for every partition of $[K:E]$.

`cyclicInductionPrincipalGerms` uses strong induction on $[K:F]$, computed
as the quotient of the two absolute degrees so that the base field can
vary. For $r=1$ the determinant of multiplication by the unit has order
zero and `cyclicInductionDegreeOneGerms` applies. For $r>1$ primitivity
excludes a scalar $z$. By `cyclicInductionPrincipalUnitFactor` there is a
principal unit $\eta$ of $F$ with $z=\eta(1+x)$, where $x$ is nonzero in
the maximal ideal, $F(x)=K$, and every factorization $x=\delta y$ with
$y$ principal has $\delta\notin F$.

The multiplication matrix identity identifies the centralizers before and
after shifting. Transport along these equalities preserves compatibility
and equality of the two ambient pushforwards by composition of measure
maps. The positive determinant order of multiplication by $x$ gives a
reduced slope $k/e$ and scaling units of order $-k$. With these measures
and units `cyclicInductionGermExistence` supplies both expansions at $x$.
In `cyclicInductionGermReduction` each required comparison now has base
$F(\delta)$ with $[K:F(\delta)]<[K:F]$, so the induction hypothesis
applies. Finally `cyclicInductionPrincipalGermStep` transfers this
coefficient identity back to $z$.
