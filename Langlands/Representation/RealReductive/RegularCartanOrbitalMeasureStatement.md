# The regular centralizer quotient in parabolic coordinates

`Langlands.RealReductive.RegularCartanOrbitalMeasureStatement R` first records
that for any parabolic pair $P$, a split parameter whose exponential lies in
${}^0G$ belongs to the split subspace of the Lie algebra of ${}^0G$. This relates
`splitPartSlice` in the Levi coordinates to `splitZeroPart` in the constant term.

Suppose $G$ is of inner type and $\mathfrak h$ is a $\theta$-stable Cartan
subalgebra with $\mathfrak h\cap\mathfrak p$ equal to the split Lie algebra of
$P$. Write $L$ for the full Levi group, $N$ for the nilradical subgroup, and $K$
for the maximal compact subgroup. For a regular $\gamma$ in the Cartan subgroup
$H=Z_{{}^0G}(\mathfrak h)$, let $Z=Z_{{}^0G}(\gamma)$. For every choice of
orbital measure data over Haar measure on ${}^0G$, the quotient measure is

$$
 d\dot x = c\,\pi_*(dm\,dn\,dk),\qquad
 \pi(m,n,k)= Z m n k, \qquad 0<c<\infty,
$$

where $dm,dn$ are arbitrary Haar measures on ${}^0L,N$ respectively, and $dk$
is probability Haar measure on $K$.

## Origin

This is a measure formulation of the parabolic reduction of regular orbital
integrals in N. R. Wallach, *Real Reductive Groups I* (1988), §7.4.1, printed
pp. 243–244. The formulation uses the split subgroup of $H$ to pass from the
ambient product integration formula to the centralizer quotient. This subgroup
commutes with $\gamma$, even when the whole Cartan subgroup is nonabelian.
The compact directions in the intermediate quotient contribute to the scalar
$c$, which also allows arbitrary Haar normalizations.
