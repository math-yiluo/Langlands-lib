# Evaluation of cocharacters on the dual torus

For a finite set of cocharacter coordinates, `dualTorusEvaluation t` evaluates
an integral vector `a` at a dual torus point `t` by the monomial
`∏ j, t j ^ a j`. The formula works with values in any commutative group. The
usual complex dual torus uses the group of nonzero complex numbers.

`dualTorusEvaluation_mulVec` expands the sums in an integral matrix `S` acting
on a vector and interchanges the two finite products. This identifies
evaluation on `S a` with evaluation on `a` at the point whose `j`th coordinate
is `∏ i, t i ^ S i j`. At a fixed point of this action, the evaluation of
`k - S k` is the quotient of two equal evaluations. Consequently, a dual
fixed point evaluating `a` nontrivially certifies that `a` lies outside
`(1 - S)X_*(T)`.

This is the lattice evaluation step used with the dual torus quotient in
Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for
real groups* (1983), §3.7, printed pp. 3.20 and 3.22. The nontrivial evaluation
is a hypothesis of the criterion.
