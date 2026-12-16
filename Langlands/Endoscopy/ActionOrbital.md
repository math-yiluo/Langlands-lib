# Orbital integrals and the unit mass formula

`Langlands.Endoscopy.ActionOrbital.UnitMassStatement` isolates the measure calculation of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.7, pp. 16–17 and the proof of Proposition 8.2.5, pp. 144–146. This module defines the integral and states the calculation.

Let a Hausdorff topological group $G$ act on a set $X$, and let $H$ be the closed stabilizer of $x\in X$. For a complex test function $f$, `orbitFunction` is the function on $H\backslash G$ with value $f(g^{-1}x)$ at $Hg$. `orbitalIntegral` is its integral against a specified quotient measure $\nu$. In the statement, `QuotientIntegration.IsCompatible` imposes the Weil integration formula with the Haar measures $dg$ on $G$ and $dt$ on $H$, with $dt$ also right invariant. Let $K$ be compact open with $dg(K)=1$.

For a subset $U\subset X$, `unitTest U` is its indicator. `IsUnitTransversal G x K U S` requires the set of $Hg$ with $g^{-1}x\in U$ to be the disjoint union of the images of $sK$ for $s$ in a finite set $S$. Thus the pullback of the test is constant on those images and zero off them. With $H_s=H\cap sKs^{-1}$, the statement asserts integrability and
$$O_x(1_U)=\sum_{s\in S}dt(H_s)^{-1}.$$
The volume of each image is the ratio $dg(sK)/dt(H_s)$, the setting of `QuotientIntegration.measureReal_cosetImage_eq_div`. If a compact open subgroup $L$ of $H$ is contained in every $H_s$, the statement also asserts positivity of the finite indices and
$$dt(L)\,O_x(1_U)=\sum_{s\in S}[H_s:L]^{-1}.$$
Here `Subgroup.relIndex` returns zero for infinite index. The positivity assertion rules that out. The second formula is motivated by the partition of each $H_s$ into translates of $L$ of equal measure.

In §8.2.5 the stabilizer is $I_{\gamma_\xi}(F_v)$, the test is the integral Lie algebra, $K=G(\mathcal O_v)$ and $L$ comes from $J'_a(\mathcal O_v)$. The identification of the indices with automorphism counts, existence of finite representatives, transport of centralizer measures and summation over the rational classes are further inputs to that application.
