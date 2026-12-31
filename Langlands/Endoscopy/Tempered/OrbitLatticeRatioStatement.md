# Independence of the lattice in the orbital volume ratio

Fix finite-dimensional spaces $Y$ and $B$ over a nonarchimedean local field $F$,
with their module topologies and Borel additive Haar measures $\mu$ and $\nu$.
Let $\beta$ be a nondegenerate symmetric bilinear form on $Y$, let $d$ be a
linear endomorphism skew-adjoint for this form, and let $C:B\to Y$ be
an injective $F$-linear map with image $\ker d$. Fix a continuous nontrivial unitary additive character $\psi$.

`OrbitLatticeRatioStatement` says that if both $L$ and $M$ are compact open
additive subgroups satisfying

$$
\{y\mid \psi(\beta(z,dy))=1\text{ for all }z\in A\}= A+\ker d
\qquad (A=L,M),
$$

then the two complex volume ratios agree,

$$
\frac{\mu(L)}{\nu(C^{-1}L)}=\frac{\mu(M)}{\nu(C^{-1}M)}.
$$

This is an auxiliary consequence of the quotient lattice volume calculation.
For the comparison of regular nilpotent terms in AGIKMS, Appendix D.4, p. 189,
$d$ is a commutator, $C$ gives coordinates on its kernel and $\mu$ is the
self-dual measure for $\psi$ and $\beta$. In that case this equality allows
the lattice used to normalize a matrix orbital integral to be replaced by a
Whittaker lattice with the same annihilator property. The measures, character
and coordinates are fixed throughout.
