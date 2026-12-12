# The rank-one central index and character lift constant

Let $F$ be a nonarchimedean local field containing a primitive $n$-th root of
unity, with $n$ nonzero in $F$. Suppose the cocycle defining $G$ on
$\mathrm{GL}_1(F)$ with coefficients in $\mu_n(F)$ has diagonal formula
`torusPairing H c`, where $H$ is skew and its left radical is $(F^\times)^n$.
`KPRankOneLiftNormalizationStatement` says that for a natural number $l$ with
$l^2=[G:Z(G)]$, one has
$$
\mathrm{kpCharacterLiftConstant}(F,1,n,c)\, l = n.
$$
This is the numerical identity needed to combine the degree from the
Heisenberg construction with the character sum over a rank-one power fibre.

## Derivation

Put $d=\gcd(n,2c)$ and $m=n/d$. In `kpRankOne_center_index`, compose projection
with determinant. The result is surjective by lifting scalar matrices through
the cocycle section. By `cover_mem_center_iff_scalarCenterExponent` and
`RankinSelberg.scalar_determinant_rankOne`, the centre is the inverse image of
$(F^\times)^m$. Thus the central index equals the index of this power subgroup.

In `kpRankOneLiftNormalization`, raising a primitive $n$-th root to the $d$-th
power gives a primitive $m$-th root, so $\#\mu_m(F)=m$. The formula
`kpLocalUnitPowerIndex` now gives $l^2=m^2/|m|_F$. Taking nonnegative square
roots shows $\sqrt{|m|_F}\,l=m$. Finally $n=dm$ gives
$$
d |d|_F^{-1/2} |n|_F^{1/2} l = d\sqrt{|m|_F}\,l = n,
$$
which is the claimed equality by the definition in `KPCharacterLift`.
