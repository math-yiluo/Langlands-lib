# Exact orbital factorization with noncommutative centralizers

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Corollary 7.3 on p. 387 and §§9.2–9.3 on pp. 392–393, uses unit orbital integrals outside a finite set and consistent measures to pass to adelic orbital integrals. `SingularOrbitalProductStatement` isolates an exact product calculation using `TraceFormula.splitTwistedOrbital_product` with identity twists. It states the measure normalization explicitly and allows noncommutative centralizers.

Let $G$ be affine and locally of finite type over a number field $F$. Suppose the standard Haar measure on $G(\mathbb A_F)$ is right invariant. Use `AdelicHaarFactors` $N$ with local Haar measures and open subgroups $U_v$, compact of volume one off a finite set $S$, with the uniform integrality and openness for the away subgroups required in that structure. Enlarge to a finite $T$ enumerated by $d:\operatorname{Fin}(n)\simeq T$. Split the adelic group into the product on $T$ and the kernel of projection to $T$, called the away group. Write $K$ for the subgroup of the away group with components in $U_v$ off $T$.

For $x\in G(\mathbb A_F)$ assume, at every $v\notin T$, that $x_v\in U_v$ and that $g^{-1}x_vg\in U_v$ implies $g\in G_{x_v}(F_v)U_v$. Use a right invariant Haar measure on the centralizer of the away component giving its intersection with $K$ volume one. At $d(i)$ use a right invariant Haar measure $m_i$ on the centralizer and a quotient measure $\nu_i$ compatible with $N$ and $m_i$.

On the adelic centralizer take a right invariant measure $M$ finite on compact sets and positive on nonempty open sets. Let $Q$ be compatible with $s$ times standard adelic Haar and $M$, where $s>0$. For some measurable sets $B_i$ in the local centralizers require $0<\prod_i m_i(B_i)<\infty$ and
$$
M\{c:c_{d(i)}\in B_i\ \text{for all }i,\ c^T\in K\}
 = s\,N.\mathrm{scalar}\prod_i m_i(B_i).
$$
Here $c^T$ is the away component, and $N.\mathrm{scalar}$ is the ratio of standard adelic Haar to the ambient product measure using the normalized away Haar. This single volume compares the two centralizer normalizations.

For `IsAdelicFactorization` at $T$, the adelic function is the product of the given local functions on $T$ times the indicator of $K$ on the away group. Its orbital integral at $x$ for $Q$ equals the product over $i$ of the local orbital integrals for $\nu_i$. The equality uses the integral operation on complex functions. Integrability and verification of the normalization for any particular system of canonical measures are separate questions.
