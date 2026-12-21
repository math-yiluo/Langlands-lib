# Realization of the common Lie grades over the residue field

`Residual.Grading` describes one realization of a finite group and
its actions on the depth quotients. The ambient group $G$ over the
residue field $k$ is connected reductive of absolute rank bounded by
the rank of the character lattice. An action of $\mu_m$ on $G$, with
$m$ invertible in $k$, gives the grading of `GradedNilpotent.grade`.
The common finite group is identified with the rational points of the
full fixed subgroup $C$. The latter is required to be smooth, affine
and closed in $G$.

At each rational depth $d$, `lie d` is injective, additive, compatible
with multiplication by $k$ and equivariant for the full group. If
$md=n$ is integral its image is precisely the weight space indexed by
$n$ modulo $m$. At every other depth the common grade is zero. The
structure specifies the spaces and actions, with no comparison of
brackets required. `Grading.Nilpotent` tests the image by strictly
positive weights for some rational cocharacter of $G$.

`Transport.smul_mem_grade` proves closure under residue scalars directly
in the descent equations. The Galois action fixes the scalars and the
remaining multipliers commute with them. `Grading.mem_grade` applies
the range equality to the image of a vector. `Grading.connected` maps
rational points of the identity component of $C$ into the finite group,
and `connected_smul` follows by equivariance and cancellation of the
group equivalence.

The formulation combines the graded decomposition of Waldspurger,
`waldspurger-endoscopie-changement-caracteristique-preprint`, §2.9(1),
with the full fixer quotient of
`waldspurger-2009-changement-integrales-ponderees`, §3.3. The character
at depth $d$ is written as a weight of a finite group of roots of unity
as in `GradedNilpotentRaising`. The module does not assert that a
realization exists.
