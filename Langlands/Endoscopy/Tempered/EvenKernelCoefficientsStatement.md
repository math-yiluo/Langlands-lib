# Regular coefficients for even special orthogonal groups

`Langlands.Endoscopy.Tempered.EvenKernelCoefficientsStatement` specializes
the kernel and coefficient calculation used in AGIKMS, Appendix D.4,
p. 189, to the defining representation on
$H^m\perp\langle 2,-2d\rangle$. This is a derived result about individual
regular orbits in the identity component. For the disconnected orthogonal
group, Remark D.2.2 takes test functions and the normalizer parameter
for the identity component and divides each packet sum by the respective
component index. Those packet sums are outside this calculation.

Let $F$ be a nonarchimedean local field of characteristic zero with a
complete ultrametric norm, $K$ an algebraic closure and $d\in F^\times$.
For every $m\geq 0$, `ClassicalKernelCoefficients` gives affineness and
local finite type for the determinant-one isometry scheme, identifies
its rational group and Lie algebra with `evenPoints` and `lieSpace` by
the defining representation and its differential, and intertwines the
adjoint actions. The identifications are topological. There is an
exponential chart at zero taking zero to one with `ConjugacyChart`.
For every $c\in F^\times$ one obtains the invariant nonsingular symmetric
pairing given in these coordinates by $c\operatorname{tr}(XY)$.

For any rational exponential chart at zero and any nontrivial unitary
additive character $\psi$, `KernelGermCoefficients` holds for the
regularity condition that $y$ is nilpotent and $y^{2m}\ne0$, with
orbit dimension $2m(m+1)$. Under its connected reductive, topology,
measure, germ, homogeneity and orbit fiber hypotheses this gives a
compact normalized kernel, the corresponding rescaled germ and stable
row slices. Each regular coefficient of the rescaled germ is the
indicator of a nonzero Whittaker space under the stated multiplicity
bound for that orbit.

`EvenOrthogonal.WhittakerAt` specifies the subgroup and character in
matrix coordinates. A rational similitude carries $y$ by conjugation
to the half-shift. The induced topological group automorphism pulls
back the standard unipotent subgroup and its character for
$t\mapsto\psi(ct)$. These are further pulled back by the rational point
identification. The kernel uses $\psi$ itself.
