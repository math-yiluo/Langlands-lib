# Sections near semisimple powers

Let $M$ be a finite-dimensional vector space over a characteristic-zero nonarchimedean local field $F$, and put $R=\operatorname{End}_F(M)$. Assume `KPMezoAssumptionOne n r c`, $\dim_F M\le r$, and $n\ne 0$ in $F$. For a locally split central extension of $R^\times$ with coefficient group killed by $n$, `kpPowerSection` constructs a continuous conjugation-equivariant section near $s^n$ whenever $s$ is a unit with semisimple $s^n$. The domain is a conjugation-invariant clopen subset of $R$ containing $s^n$. The point $s^n$ can be singular.

## Polynomial translation

The construction `KPInvariantSection.powerTranslate` works with any polynomial $q\in F[X]$ and a section $L$ on $U$ in a finite-dimensional algebra. Take the preimage of $U$ under

$$
d(x) = q(x)^n x.
$$

This preimage is clopen and invariant because $d$ is continuous and commutes with conjugation. On this preimage $d(x)$ is a unit, so $q(x)$ is a unit by commutation and positivity of $n$. Define the new section there by

$$
   x\longmapsto \big(\widetilde{q(x)}^{\,n}\big)^{-1} L(d(x)).
$$

The $n$th power of a lift is independent of the lift. The continuity and conjugation formulas for `kpNthPowerLift` therefore give the required properties of the section, and projection cancels the factor $q(x)^n$.

To place $s^n$ in the domain, set $t=s^n$. By `kpPolynomialRoots_nonempty`, a root $z$ with $z^n=t$ exists in $F[t]$. Right multiplication by $z$ is injective there, since $z$ is invertible in $R$. The Artinian ring criterion makes $z$ a unit in $F[t]$, so its inverse has the form $q(t)$. This proves `kpInversePolynomialRoot` and gives $d(t)=1$. Apply the translation to the section `kpInvariantSection_one`.
