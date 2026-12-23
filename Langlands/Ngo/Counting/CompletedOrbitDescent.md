# Completed Frobenius coordinates for rational orbits

`CompletedOrbitDescentStatement` compares the coordinates used on the two sides of the local counting argument in Ngô §§1.7 and 8.2.4–5. This is an internal consequence of fixed-section descent and the comparison of geometric transporters. The application to the adjoint action concerns the action, orbit and transport identities in `Nonstandard.ReductiveLieOrbit.PicardData`.

Let $F$ be a nonarchimedean local field and $K/F$ a separably closed Galois extension. Construct $L$ by completing the maximal unramified extension in the chosen separable closure of $F$. Use a lift of geometric Frobenius to induce $\tau$ on $L$. For an affine group scheme $G$ locally of finite type over $F$, let $B=G(K)$ and $H=G(L)$ with $\sigma$ induced by $\tau$. There exists a group isomorphism $E$ from the Galois fixed subgroup of $B$ to the $\sigma$-fixed subgroup of $H$. Each element and its image are extensions of a common rational point.

For every action on a separated $F$-scheme $Z$, Frobenius intertwines the $H$-action with $\sigma$. There is a bijection $f$ from Galois fixed sections over $K$ to Frobenius fixed sections over $L$. It matches extensions of each rational section and respects the actions via $E$.

If the stabilizer of a rational section $x$ is identified with a torus, then $f$ matches the fixed sections in the full $B$-orbit of $x_K$ with those in the full $H$-orbit of $f(x_K)$. Let $p$ and $g$ transport these base points to corresponding fixed sections. For every Frobenius fixed stabilizer element $a$ and Galois fixed $z$ such that $z=pE^{-1}(a)p^{-1}$, one has $E(z)=gag^{-1}$. This comparison concerns group and set actions only. Topologies, integral conditions, and measures are separate.
