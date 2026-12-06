# Integration of the finite Hecke test

In the proof of Kottwitz's Lemma 4.2 (1992, p. 661), the finite
Hecke action in the spectral term comes from integrating a
bi-invariant function against the finite representation.
`LevelHecke.toComplexFunction` evaluates a level Hecke element on
the coset of each group element. Its bi-invariance follows from
the permutation action on the coset space. Openness of the level
gives local constancy, and compactness of the level gives compact
support because only finitely many cosets occur.

`integral_toComplexFunction_smul` partitions the support into
those cosets. A right-level-invariant vector-valued function is
constant on each coset, and each coset has measure one for the
normalized left Haar measure. Evaluating the representation
on a fixed vector therefore gives the sum defining the algebraic
Hecke action. In `integral_finiteWeightedHecke_smul_apply`, the
finite scale weight in the test cancels the scalar by which the
finite action was twisted.
