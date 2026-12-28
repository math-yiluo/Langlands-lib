# Height support of weighted integrals with a system

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.7(1), p. 198, state the multiplier identity and the resulting support assertion. II.1.9, p. 212, extends them to the integral defined by (4)–(5), pp. 210–211. `SystemHeightLaws` is a conditional version for measured perturbations, with an extension to a carrying set.

Write $C=\widetilde H_{\widetilde G}$ and $y(p)=C(j(p))$ for the inclusion of the twisted Levi. The chart uses the chosen twist as origin, so each fixed rational character $\chi$ gives the coordinate $\log|\chi(x)|_F=-v_F(\chi(x))\log q$, with $q$ the residue cardinality. The affine inclusion is part of $j$. For either ordinary or system point values the assertion is

$$I(p,(b\circ C)f)=b(y(p))\,I(p,f).$$

The test $f$ is compactly supported and locally constant. The multiplier $b$ may be any complex function on the discrete height image. The Haar and quotient measures and the character in the rows stay fixed on both sides. In particular the translated noninvariant terms use the same square root of the absolute discriminant and the same quotient by the neutral centralizer throughout this identity.

`InvariantInputs.SpectralHeight` asks that each proper spectral map carry multiplication by $b\circ C$ to multiplication at the projected affine height on orbital evaluations. For `FiniteDescent` the point formula holds also for each translated invariant row, simultaneously for all intermediate Levis sufficiently near one in general position, for each fixed $b,f$. For `SystemIntervals.Compatible` the statement applies to the comparison functional with the same spectral hypothesis on the ambient row.

For the geometric extension assume measured generators agree with the ambient system, the character is unitary, orbit closures contain finitely many orbits and the comparison scalars are conjugacy invariant. If $O$ carries $\delta$ and $b$ is constant with value $z$ on $y(O)$, the multiplier acts by $z$ on $I(\delta,B,\cdot)$. In particular this functional annihilates every test vanishing on $C^{-1}(y(O))$.
