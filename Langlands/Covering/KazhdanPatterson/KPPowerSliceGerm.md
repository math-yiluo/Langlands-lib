# Matching power germs on the semisimple root slice

Let $F$ be a nonarchimedean local field of characteristic zero and $M$ a
nonzero finite-dimensional $F$-vector space. Suppose that $\dim_F M\le r$,
`KPMezoAssumptionOne n r c` holds, $n$ is nonzero in $F$, and $F$ contains a
primitive $n$th root of unity. Fix a Haar measure on $\mathrm{GL}(M)$ and a
semisimple unit $s$ of $A=\operatorname{End}_F(M)$.

For each Schwartz–Bruhat test $g$ on $A$, `kpPowerSliceGerm` gives a test $f$
on $A$ satisfying `KPPowerSliceGerm`. For every sufficiently small $X$ in
$R=C_A(s)$, write $z=s(1+X)$. If $z^n$ is regular then $z$ is regular and
the normalized orbital integrals of $g$ at $z^n$ and $f$ at $z$ match via
the identity on the common stabilizer. The two ambient orbital integrals use
the same group Haar measure. This assertion concerns the slice, and requires
no regularity of $s^n$.

The general lemma `kpPowerSliceGerm_of_descent` assumes embedded orbital
descent from $T=C_A(s^n)$ to $R$ in a nonzero semisimple algebra. Apply
`kpUnitSliceMatch` at $s^n$ to get a test on $T$. Then
`KPOrbitalDescent.powerShift` gives a Haar measure on $R^\times$ and a test
on $R$ at $X$ matching the test on $T$ at $P(X)=(1+X)^n-1$, viewed in $T$.
Continuity and $P(0)=0$ allow the two germs to be composed since
$s^n(1+P(X))=z^n$. Use the reverse test construction of `kpUnitSliceMatch`
at $s$ to obtain $f$. Both resulting matches from $X$ induce the same map on
units. `KPOrbitalMatchVia.cancel` reverses one match at the regular point
$z$ and composes to give the identity on the ambient stabilizers.

In the endomorphism algebra, the squarefree minimal polynomial of $s$ also
annihilates left multiplication by $s$. This gives the required semisimplicity
of that action. `kpPowerOrbitalDescent` supplies embedded descent because
$s^n$ is semisimple.
