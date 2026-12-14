# A Witt unit for the multiplier of a period pairing

Let $W=W(k)$ for a perfect algebraically closed field of characteristic $p$, and let $r>0$. Given a unit $u$ of $W$, `periodUnit` chooses a unit $d$ with $u\sigma^r(d)=d$. In particular a pairing value $z$ with $u\sigma^r(z)=z$ becomes fixed by $\sigma^r$ on division by $d$, without changing the integrality of $z$.

This is the rank one case of the integral Lang argument in `HarrisKottwitzCrystalPeriodBasis`. Apply it to the scalar matrix $u^{-1}$. The single entry of the solution is invertible by the matrix inverse identity and satisfies $\sigma^r(d)=du^{-1}$. The lemma `sigma_fraction` identifies iterated Witt Frobenius with the restriction of the fraction field Frobenius by induction. Thus `periodUnit_spec` gives the normalization identity in the field where the period pairing takes values.
