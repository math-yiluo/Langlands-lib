# Simultaneous transport preserves the rational matching locus

At the start of §5.4 of *À propos du lemme fondamental pondéré tordu*,
pp. 151–152, Waldspurger changes the stable representative so that the
torsion part is integral. `IntegralRepresentative` records the effect
needed on the diagram locus at a strongly regular argument. It retains
one conjugating element for both Jordan factors. No rational conjugator
or equality of individual rational conjugacy classes is asserted.

On a `RegularDiagramFibre`, conjugation by $y$ on the endoscopic side
changes the conjugating element $h$ in the torus equation to $yh$.
This preserves the regularity tests on the reference tori. The same
change in the geometric equation for any twisted point, with inverse
change by $y^{-1}$, proves `RegularDiagramFibre.pair_conj`.

Suppose that both endoscopic points satisfy the given central Galois
equation. Starting from a rational diagram, apply the geometric implication
of `DiagramRemovalStatement`. Keep the twisted point and its chart
rationality. After the change in the geometric equation, apply
`RegularDiagramFibre.joins` using the geometric class and diagram existence
statements, a pinning and a fixed regular direction. The argument works
in each direction. This proves `locus_conj`, an equality of subsets of
the original twisted space.

`DiagramJordan.representative` uses a torus position, Weyl–Lang and
adjoint coordinates for a subgroup containing the unipotent factor.
Apply `TorsionPosition.integral` followed by `Transport.align_fixed`.
The new unipotent factor is Galois fixed and the torsion factor retains
the same central cocycle. Their product therefore satisfies the required
equation. Conjugation is a continuous automorphism for the topology on
geometric points induced by the spectral norm. It preserves compactness
of the cyclic closure and convergence of iterated residue-characteristic
powers to one. The torsion equation and commutation are preserved by
multiplicativity. The transported fibre supplies commutativity of the
new centralizer, and `locus_conj` identifies the matching loci.
