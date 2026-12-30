# Centre descent for compact saturation bounds

`CartanSaturation.centerDescent` proves `CenterDescentStatement`. Let $Z$ be the nonzero centre of $L$ and $D=[L,L]$. The hypothesis that the radical equals $Z$ in characteristic zero gives a Killing central quotient and a Killing derived algebra. The decomposition $L=Z\oplus D$ implies $\dim D<\dim L$, so the assumed compact bound applies to $D$.

Fix an abelian parameter subspace $T$, Haar measures $\mu,\nu$ on $L,T$, and a compact $K\subseteq L$. If $Z$ is not contained in $T$, every regular parameter set is empty because each adjoint kernel contains $Z$. In this case take constant zero. Otherwise put $T'=T\cap D$ inside $D$, which is abelian. Write $e:Z\times D\to L$ and $t:Z\times T'\to T$ for the two addition isomorphisms. Choose additive Haar measures $\rho,\sigma,\tau$ on $Z,D,T'$ respectively. The lemma `preimage_volume` provides fixed finite factors $c,d$ such that
$$
\mu(S)=c(\rho\times\sigma)(e^{-1}S),\qquad
(\rho\times\tau)(t^{-1}B)=d\nu(B).
$$

Apply the compact bound in $D$ to the projection $A$ of $e^{-1}K$ onto $D$, obtaining a constant $C$. For any regular $B\subseteq T$ of level $\delta$, every section of $t^{-1}B$ is open in $T'$. Its parameters have adjoint kernel $T'$ and the same half-discriminant $\delta$ by `ker_splitParam` and `discriminant_derived`. Thus `regular_section` allows the use of $C$ on every section.

Take $S=K\cap\operatorname{sat}(B)$ and relate $x\in T'$ to $y\in D$ when $y\in A$ lies in the saturation of $\{x\}$ in $D$. By `sat_splitParam` every point of $e^{-1}S$ comes from a related parameter with the same central coordinate. The image of each parameter section under this relation is contained in its saturation intersected with $A$. Its measure is bounded by $C\delta$ times the section's parameter measure. Applying `prod_le_of_sections` to this relation gives
$$
\mu(S)\le cC\delta(\rho\times\tau)(t^{-1}B)=cCd\delta\nu(B).
$$
The finite constant $cCd$ is independent of $B$ and $\delta$.
