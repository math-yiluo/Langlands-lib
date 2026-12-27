# Dual generators of real row shifts

This is a sufficient condition for separation of matching rows, derived for the real simultaneous transfer problem of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.2–3 and I.4.13. Assume that the full centralizer of the strongly regular base point is a torus $T$. Write $H$ for the subgroup of $H^1(\mathbb R,T)$ labeling rational classes.

`KFrame.dualCharacter` is the homomorphism
$$
 \widehat T^\Gamma \longrightarrow \operatorname{Hom}(H,\mathbb C^\times)
$$
obtained by restricting the real sign pairing. Every character of $H$ extends to full first cohomology by `KClassSubgroup`. Surjectivity of the sign pairing in `KRealDual` thus gives surjectivity of this map. The quotient by its kernel is isomorphic to the character group and has order $|H|$ by finite abelian duality.

For regular matching rows with common representatives, `liftable` consists of those fixed points $s$ for which every row admits a change of cycles projecting to some $t$ with $t/s$ in the kernel. The projection, the variation, the point $t$ and the resulting row can all vary with the starting row. The projection identity in `KRealDual` and the shift identity in `KCycleRows` imply that the character of $s$ is an available shift.

`Generates` asks for the liftable points together with the kernel to generate the fixed dual group algebraically. The preimage of the subgroup of available shifts then contains all generators. Surjectivity gives every character as an available shift, and detection by the sign pairing gives `Generates.separates`. This does not assert the generation hypothesis for a particular endoscopic family.
