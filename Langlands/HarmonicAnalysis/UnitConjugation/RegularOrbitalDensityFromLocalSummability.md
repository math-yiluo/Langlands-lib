# Regular orbital density from local summability and nilpotent orbital integrals

`lieAlgebraRegularOrbitalDensityFromLocalSummability` derives
Harish-Chandra's Theorem 3.1 for the Lie algebra of the unit group of a
finite-dimensional semisimple algebra. Its inputs are local
summability of Fourier transforms of regular orbital distributions,
existence and absolute convergence of nilpotent orbital integrals,
and their square-dilation homogeneity. The field and algebra universes
are independent.

Use strong induction on the dimension over the given nonarchimedean
local field of characteristic zero. Semisimple descent gives density
for tests vanishing on the central nilpotent translates, and the
central nilpotent reduction then gives the criterion involving
distributions supported on each translate. Nilpotent orbital
convergence supplies finite-dimensional spanning for the nilpotent
invariant distributions. In a commutative algebra this gives the
one-point calculation on the trace-orthogonal complement of the center.

In a noncommutative algebra, the off-cone step and local summability
give Fourier stability at the current dimension. To obtain Fourier
stability on the trace-orthogonal complement, extend a test by the
tensor product with a central bump of nonzero integral, apply
Fourier stability on the algebra, and restrict the Fourier transform
back to the complement. The restricted transform is the transform on
the complement scaled by the integral of the bump. The homogeneity
argument gives nilpotent annihilation there. Central translate
reduction finishes the dimension step.

The induction uses the local summability assertion of Theorem 1.1,
the nilpotent orbital ingredients of Lemmas 3.2 and 3.3, and the
semisimple and central nilpotent reductions of §§3.3–3.5 in
Harish-Chandra, *Admissible invariant distributions on reductive
p-adic groups* (AMS, 1999).
