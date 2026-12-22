# Measured geometric transfer to a real K-space

This implements the passage to components and the transpose on prescribed
supports for a single endoscopic datum in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.5.7 (p. 134),
using the archimedean support conditions of I.5.2 and I.5.5.

Fix a continuous transfer $L$ from the K-space invariant quotient to the
stable auxiliary quotient. For each component require `MatchingSupport`
for $L$ restricted to that component by extension by zero. This consists of
the matching equations and density, the two class parameters and their
norm from `ArchTranspose`, and the Jordan conditions and finite parameter
sets of `ArchJordan`. The chosen source set in each case is the component
intersection of $O$. The chosen stable set downstairs is $U$. The parameters
may differ among components. We also require continuity of stable orbital
functions in the regular variable.

`Component.comp_mem` applies `ArchIntegrals.Parameters.transferOver` to the
component restriction and obtains finite rational orbit support over the
specified intersection. `KOrbital.transferOver` sends a stable form $d$ to
$d\circ L$. The criterion `mem_over` proves membership in the K-space
geometric subspace from those component conclusions. `transferOver_sum`
computes evaluation by summing the component evaluations, while
`transferOver_empty` proves vanishing on a component disjoint from $O$.

`measuredTests` and `transferGeom` insert the common K-space Haar line and
its dual, and the corresponding lines for the endoscopic group downstairs.
The two coordinate lemmas reduce `transferGeom_pairing` to evaluation of
the transpose. Existence and continuity of test transfer, the geometric
parameter hypotheses and compatible component normalizations are inputs.
