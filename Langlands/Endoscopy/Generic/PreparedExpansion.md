# Local character expansion on a prepared invariant fiber

`PreparedExpansionStatement` connects the orbital geometry in `GermPreparation` with the local Howe criterion. This is an internal step toward the germ comparison in AGIKMS, Appendix D.3, used in the proof of Theorem D.1.2. The field is nonarchimedean local of characteristic zero. Fix the character family, the group Haar measure, a finite set of regular indices, the regular and lower distributions, and the representatives of the regular orbits.

Assume `GermPreparation` for the given invariant map $χ$ and identify $N$ with the fiber of $χ$ through zero. Use a chart sending zero to the identity and intertwining the action with conjugation whenever both arguments are in the chart. Take a symmetric nondegenerate invariant bilinear form, an additive Haar measure and a unitary additive character to define the Fourier transform $T$. Let the units $t_n$ tend to zero in the field.

The analytic hypothesis concerns each member of the family and every distribution $Q$ whose value on $Tφ$ gives the character on tests corresponding to $φ$ in the chart. For the dilates $R_n$ of $Q$ by $t_n^2$, `LatticeInvariance` must imply `LocalHoweBounds N R`.

The conclusion gives regular and lower coefficients realizing `AtOne` with the original distributions and their square homogeneity. The resulting `GermModel` satisfies `OrbitFiber` and `Orbital`, the regular distributions are `InvariantOrbital` at the given representatives, and the character germ has `InvariantFiber`. At every regular index, `Lattices` for a subgroup and character implies `AtOrbit` for that same pair. Existence of these lattices and verification of the analytic bounds remain separate questions.
