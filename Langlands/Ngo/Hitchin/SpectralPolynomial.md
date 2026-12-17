# Incidence coordinates for the spectral polynomial

For $G=\mathrm{GL}(r)$, Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §4.4.1 (p. 59), gives the equation of the spectral curve in the
total space of the twisting line. In a frame, the polynomial is
$$
P_r(T)=T^r-a_1 T^{r-1}+\cdots+(-1)^r a_r.
$$
`Spectral.polynomial` uses Horner's rule, starting with $P_0=1$ and taking
$P_{n+1}=T P_n-(-1)^n a_{n+1}$ on the successive prefixes of the coefficient
tuple. Index `i : Fin r` represents $a_{i+1}$. The polynomial is monic over
every commutative ring, and has natural degree $r$ over a nontrivial ring.
The proofs use that multiplying by $T$ raises the degree and subtracting a
constant cannot change its positive leading term.

For $r=n+1$, `incidenceEquiv` identifies affine $r$-tuples with pairs of a
coefficient tuple and a root, over any commutative ring. In incidence
coordinates the tuple consists of $a_1,\ldots,a_n,t$. The map `coefficients`
retains the prefix and sets $a_{n+1}=(-1)^n tP_n(t)$. Substitution proves the
root equation. Conversely the equation forces this last coefficient since
$(-1)^n$ is its own inverse. Thus replacing the last slot with the root
recovers the incidence coordinates.

The formulas commute with ring maps by induction on the recurrence. The same
induction shows that scaling $t$ by $s$ and $a_i$ by $s^i$ scales $P_r(t)$ by
$s^r$. Consequently `coefficients` respects the weights $1,\ldots,n,1$ on
incidence coordinates and $1,\ldots,n,n+1$ on coefficients. These identities
allow the same construction in varying line frames.
