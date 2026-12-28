# Specialization near the smaller split center

`ScaledSpecializationLaws` gives the local coefficient calculation of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.7(9)–(11), pp. 202–203, for the variant indicated in II.1.9, p. 212. It uses the rational character convention of II.1.8, pp. 208–209, the projection in II.1.8(9), p. 208, and the scaled product of II.1.9(3) and the formula preceding (4), pp. 209–210.

Let $j(z),t(z)$ tend to one in the two split tori. `CharacterRestriction` means that there is a positive integer $n$ with $n\chi$ and $n\psi$ integral such that $(n\chi)(j(z))=(n\psi)(t(z))$ eventually. For the rational germ $\chi(x)=\exp\langle\chi,\log x\rangle$ write $B_\chi(x)=|\chi(x)-\chi(x)^{-1}|_F$ with the residue-normalized absolute value. If $B_\psi(t(z))$ is eventually nonzero, then

$$B_\chi(x)=B_\psi(t(z))\qquad\text{for all sufficiently late }z
\text{ and all }x\text{ sufficiently near }j(z).$$

The neighborhood may depend on $z$. There is no coprimality condition on $n$.

Take a complete Levi interval with split components $A_k$, $a=A_\top$ and $b=A_m$. For a root $\beta\in T$ with nonzero projection to $b$, impose the character condition on the coordinates of its projections to $a,b$. Assume rational ray support at $a$, vectors $\rho(\beta)$ parallel to the roots, and that $\tau$ on the nonzero projections to $c\supseteq b$ is the sum of the orthogonally projected $\rho$ vectors on each fiber. Write $f(x),g(t(z))$ for the resulting scaled products on $a,b$, using the bases above and the exponent $i\Lambda(\rho_{\rm projected})/2$. The coarser torus parameters are eventually off all its rational walls.

For the same order of neighborhoods as above and every $r\le m$, each finer chamber containing the coarse positive set in the subsystem vanishing on $A_r$ gives the coarse product upon extending the parameter by orthogonal projection. Moreover,

$$\sum_k d_{r,\top}(m,k)\,[f(x)]_{A_k,a}=[g(t(z))]_{A_r,b}.$$

Here $[\,\cdot\,]$ denotes the zero value of the chamber sum with inverse $\theta$ factors off their walls. Each $\theta$ is the product of simple-root evaluations at the imaginary parameter divided by the Euclidean Gram volume. The coefficient is the absolute Euclidean Jacobian of addition from $(a\cap b^\perp)\oplus(a\cap A_k^\perp)$ to $a\cap A_r^\perp$, zero outside $r\le k$ or when addition is not an isomorphism.
