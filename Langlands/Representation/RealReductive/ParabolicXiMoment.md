# A spherical integral on the Levi slice

In `Langlands.RealReductive.ParabolicPair`, let $P=MAN$ and
$S=MA\cap{}^0G$. Write $z=m\exp Y\in S$. The maps `sliceM` and `sliceRho`
return $m$ and $\rho(Y)$, respectively. For any ambient coordinates $d$ and
Haar measure on $N$, `xiFiber` denotes the nonnegative extended integral

$$
 F_t(z)=e^{\rho(Y)}\int_N W_{d,t}(zn)\,dn,
 \qquad W_{d,t}=\Xi_d(1+\sigma)^{-t}.
$$

`exists_xiFiber_le` gives coordinates $d_M$ on $M$ and nonnegative $t,C$ such
that $F_t(z)\le C\Xi_{d_M}(m)$ everywhere. This is the intermediate estimate
used in `ConstantTermXiEstimate`. The argument derives it from parabolic
spherical induction and `SphericalXiLocalization`.

## Finite integral

Choose compatible coordinates $d_M,D$ from `parabolicSphericalInduction`.
By `finite_ambient` the integral of $W_{d,t}w_D$ on ${}^0G$ is finite for some
$t\ge0$, where $w_D$ is the Iwasawa weight. Use `average` on the left over
$K_M$, then use `exists_pos_eq_smul_map_inducingSliceCompactMul` to integrate
in the order $znk$, up to a positive Haar normalization. At $znk$ the average
of $w_D$ is $e^{\rho(Y)}\Xi_{d_M}(m)$ by the induction identity. The other
factor is independent of $k$ by right compact invariance. Tonelli therefore
gives `finite_xiFiber_moment`, the finiteness of
$\int_S F_t(z)\Xi_{d_M}(m)\,dz$. All changes of order here use nonnegative
integrands. In particular no pointwise integrability along $N$ is assumed.

## From the integral to a uniform bound

The product coordinates `leviSliceCoordinates` transport a two-sided Haar
measure to $S$ from $M$ and the additive split slice. The former is
unimodular and the latter is abelian. Measurability of $F_t$ follows by
integrating a jointly continuous weight. The comparison under compact left
translations follows from `weight_compare` and boundedness of the negative
of `sliceRho` on compact sets.

For $j\in K_M$, lift $j$ with trivial split coordinate. Conjugation by $j$
preserves Haar measure on $N$. Indeed the union of the conjugates of a compact
identity neighborhood by $K_M$ is compact, is a neighborhood and is invariant.
Its positive finite measure forces the Haar scaling factor to equal one.
Moving $j$ through $n$ and using right compact invariance now gives
$F_t(zj)=F_t(z)$. Apply `XiLocalization.spherical` to `sliceM` and $F_t$.
