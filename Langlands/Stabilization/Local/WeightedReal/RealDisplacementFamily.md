# Continuous inversion of the twisted commutator in families

`RealDisplacementFamilyStatement` concerns the unipotent group in the
parabolic coordinates used to study the real equisingular integral of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 185–186, and V.1.3, p. 474. It is a derived assertion
about families on any affine real unipotent group $U$ of finite type.

Suppose $X$ is a topological space and $\alpha_t$ an algebraic automorphism
of $U$ for each $t\in X$. Assume $(t,n)\mapsto\alpha_t(n)$ is continuous
on $X\times U(\mathbb R)$, and that $1-d\alpha_t$ has nonzero determinant
on the real Lie algebra of $U$ at every parameter. Then for each $t,u$
there is exactly one solution $n=N(t,u)$ of
\[
    \alpha_t(n)^{-1} n = u.
\]
The function $N$ is jointly continuous. In particular it maps every compact
set of parameter and target pairs into a single compact set of solutions.

The source of the assertion is the filtration in
`Unipotent.exists_expCoordinates`. In those coordinates the equation can
be solved by successive corrections with the inverse linear displacement.
Only strict decreases of the filtration require a correction, so the
dimension bounds the number of steps across the whole family. The
parameter space can in particular be the locus on which the displacement
in `EquisingularRadicalStatement` is invertible, with $\alpha_t$ there
taken to be the inverse radical action.
