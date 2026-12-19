# Fixed Picard kernels in positive degrees

Let $L/F$ be a valued extension, $J$ an affine commutative group scheme
over $F$, and $M,N$ integral models of $J$. Write $M_K$ and $N_K$ for
the images of the integral points in $J(K)$ after valued base change.
Suppose an $F$-automorphism $\sigma$ of $L$ preserves and reflects
integrality. Let $s$ denote the induced action on $P=J(L)/M_L$ and
$\rho$ the action on $J(L)$. Let $q:P\to C$ be a group homomorphism
such that $q([a])=1$ exactly when $a\in N_L$.

Fix $n$ and assume the integral Lang equation
$$ k\rho^n(d)=d,\qquad d\in M_L $$
has a solution for every $k\in M_L$. If a class $[a]$ is fixed by $s^n$,
take $k=a^{-1}\rho^n(a)$ and solve this equation. Then $ad$ is fixed by
$\rho^n$ and represents the same class. Thus for a field $E$ in the tower
with image $L^{\sigma^n}$, the fixed classes are exactly the images of
$J(E)$ (`picardAut_pow_fixed_iff`), by affine coordinate descent.

With compatible valuations in the tower, the map $f:J(E)\to P$ has
kernel $M_E$, and the kernel of $qf$ is $N_E$. Both assertions follow
from reflection of integrality in `TowerPoints`. The equivalence
`periodicImageEquiv` identifies $f(N_E)$ with the fixed points of the
kernel of $q$, by identifying their underlying predicates in $P$.
The relative index formula for a kernel gives `periodicKernel_index`,
$$ [N_E:M_E]=\#\{p\in P\mid q(p)=1,\ s^n(p)=p\}. $$
Lean uses the relative index and `Nat.card` here, which also allow
infinite quotients with the value zero.

If $J$ is locally of finite type and $E$ is a nonarchimedean local field,
$N_E$ is compact and $M_E$ is open, so the index is finite. Finally,
`periodicKernel_finite` assumes $F$ is a nonarchimedean local field,
$L^\sigma=F$, and $n>0$. It constructs $E$ as the field of elements fixed
by $\sigma^n$. By `periodicSubfield_finite` this is a finite extension,
and `periodicValuativeExtension` verifies compatibility of its spectral
local field structure with the valuation on $L$.

This argument extends the fixed kernel calculation of `ComponentOpen` to
positive powers. The motivation is Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Corollaries 8.1.14 and 8.2.10. For the neutral model
projection the kernel condition follows from quotient membership. The Lang
equations are hypotheses of the comparison proved here.
