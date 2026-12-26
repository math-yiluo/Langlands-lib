# Finite outside fibres at a fixed local class

In Arthur, *A stable trace formula I*, §3, pp. 44–45, (3.12), the
adelic class has a local part and unramified data outside the chosen
places. The same distinction occurs in §10, pp. 144–146, (10.21)
and Corollary 10.8. This module derives a finiteness criterion for the
ordinary outside sum and applies it to the coefficient comparison.

Let $D$ be a discrete component at radius $t$, with level $L$ and
local and outside labels $P$. The fibre of a local class $\rho$
consists of spherical classes in the central discrete support whose
local label is $\rho$. A `FibreModel` supplies a linear isometric
embedding of the Hilbert model of $\rho$ into each of these global
models. Its image is fixed by $L.K$ outside $L.V$. The embedding
intertwines the action of the local elements whose insertion in the
adelic group has height zero. These are representation-theoretic
assumptions in addition to the label map and its separation property.

## Comparing matrix coefficients

`subgroup` is the inverse image of $L.K$ under the outside projection
in `placesDecomposition`. This is open and contains the archimedean
test compact, since the infinite insertion is trivial at each finite
place. For a norm-one element $g$ of this subgroup, write $k$ for
its outside part. The compact subgroup lies in the norm-one group,
so $gk^{-1}$ still has height zero. It equals the insertion of the
local part of $g$, which therefore lies in the local height domain.
`action` removes $k$ by fixedness and applies equivariance to the
remaining factor.

Embed the distinguished unit vector of $\rho$ in each model.
`coeff_eq` identifies the resulting matrix coefficients on the
subgroup by preservation of inner products. Since $\rho$ is in the
range of the label map, the fibre is nonempty. `common` uses any
one member to obtain a continuous coefficient on the entire norm-one
group. The embedding `global` forgets the support, spherical and
fibre conditions. Applying `CommonCoefficient.finite` to its image
and pulling back proves `FibreModel.finite` under `D.FiniteProfiles t`.

## Proper induction

With finitely many inducing occurrences of the target $\pi$,
`GroupedInduction.absolute` needs the model and profile hypotheses
only on proper Levis. Each outside sum then has a finite index set
and there are finitely many sums of norms. `compare_of_models` uses
this estimate in the comparison with the grouped expansion. It
retains the given diagonal comparison, extension by zero of the
proper discrete coefficients and pointwise expansion (10.21).
It does not derive the local model, profile bounds or finiteness of
the induction transpose from the label data alone.
