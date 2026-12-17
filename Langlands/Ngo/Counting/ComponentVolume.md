# Rational components and the change of integral subgroup

`ComponentVolumeStatement` isolates the descent and measure calculation in the proof of Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), Corollary 8.2.10, printed pp. 149–150. It uses the stabilizer and quotient conventions of `IntegralModelStatement`.

Let $H$ be the stabilizer of $x$ in the fixed group of $\sigma$. A surjection $\varphi$ from the geometric stabilizer to $P$ intertwines $\sigma$ with $s$. Suppose every $a$ in its kernel admits a solution $d$ in that kernel to $a\sigma(d)=d$. Write $f$ for its restriction to $H$. For any homomorphism $q:P\to C$, set $N=\ker f$ and $B=\ker(qf)$. Then $f$ induces a bijection from $B/N$ to the $s$-fixed points of $\ker q$. Its cardinal is the relative index, with the `Nat.card` convention of zero for infinite types. If $N$ is open and $B$ is compact in a topological group structure on $H$ with its Borel measurable space, the fixed kernel is finite and every Haar measure satisfies

$$| (\ker q)^s |\,\mathrm{vol}(N)=\mathrm{vol}(B).$$

In the intended application $P$ consists of geometric points of the local Picard group for $J_a^0$, and $q$ is induced by passage to the neutral Néron model. The identification of its kernel with the neutral component, the realization of $N,B$ as the two groups of integral points, and the Lang and topological hypotheses are geometric inputs. This statement concerns their group-theoretic and measure-theoretic consequences.
