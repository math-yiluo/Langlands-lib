# Restoring the split central direction in Harris relative cohomology

An algebraic norm-one module \((\pi_K,\pi)\) extends to the Harris similitude
pair with inverse scalar weight \(m\). On the Harris stabilizer,
`harrisCentralTwistCompact` applies the actual norm-one projection and
multiplies by \((\sqrt{|\nu|})^{-m}\). On the complexified Lie algebra,
`harrisCentralTwistLie` sends \((c,X)\) to the action of
\(X-\frac c2 I\) minus the scalar \(\frac{mc}{2}\).
The compact and Lie actions restrict to the original actions on the norm-one
pair. Lean proves irreducibility from this restriction. It also proves
admissibility by including the intertwiner space for the Harris stabilizer
into the intertwiner space for the restricted finite-dimensional test
representation of \(K_c\).

`HarrisCentralCohomologyRestorationStatement` asks for compatibility of the
pair data, the \((\mathfrak g,K_\infty)\)-module property and essential
unitarity of the extended actions, and a nonvanishing implication for the
relative cohomology with coefficients. For the unitarity calculation the
Hermitian form of the norm-one action is multiplied on vectors by the
character on each argument. The squared modulus of the character is
\(|\nu|^{-m}\), and the real Lie action gives the two scalar terms
\(-mc/2-mc/2=-mc\). This is the exponent \(-m\) in
`IsHarrisEssentiallyUnitarizable`.

The scalar center lies in \(\mathfrak k\), so the quotient for the exterior
cochains is \(\mathfrak g/\mathfrak k\simeq\mathfrak g^1/\mathfrak k_c\).
In the norm-one complex the internal coefficient decomposition splits off
the cohomology of each scalar weight. If a weight \(m\) contributes in degree
\(i\), twist the norm-one module by its inverse weight. The split scalar acts
trivially on the quotient cochains and on the tensor product with the weight
\(m\) coefficient space. Equivariance for the split scalar selects exactly
this weight on the similitude side. Restriction to \(\mathfrak g^1\) preserves
the cochain differential and gives the claimed nonvanishing.

The cochain quotient model is Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, 2nd ed.,
I.5.1, printed p. 16. The module and infinitesimal unitarity conventions are
Knapp–Vogan, *Cohomological Induction and Unitary Representations* (1995),
(0.5), (1.64) and (1.86). The splitting in the formulas here is that of the
actual matrix-model Harris stabilizer in `HarrisUnitaryCentralSplitting`.
