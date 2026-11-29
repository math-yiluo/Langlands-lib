# The tame inertia quotient from the completion comparisons

`localTameInertiaQuotient_of_completion` proves `LocalTameInertiaQuotientStatement`
from `HenselianCompletionGaloisStatement` and `HenselianCompletionRamificationStatement`.
It uses the continuity and injectivity of restriction from the Galois comparison and
clauses 1 and 4 of the ramification comparison.

For a finite field `k` and `n` prime to its characteristic, choose a root `r` of
`T^n − t` in the separable generic closure. The ratio `σ(r)/r`, with `σ` acting
through completion restriction, is an `n`-th root of unity and lies in `endConstants k`.
The ratio of two choices of `r` also lies in `endConstants k`, which inertia fixes by
clause 1. This proves the action formula for every root and makes the ratio
multiplicative on inertia. A power of an `m`-th root is an `n`-th root when `n` divides
`m`, which proves compatibility. The kernel of each coordinate character is the
preimage under restriction of the Krull-open stabilizer of a root, giving continuity
into the discrete coordinates and hence into `TameRoots`.

For any `n`-th root of unity `ζ` in `endConstants k`, the roots `r` and `ζ r` are
conjugate over `endUnramifiedField k` by `endUniformizer_roots_conjugate`. Clause 1
lifts this automorphism to inertia. The compactness argument of `TameRootsTopology`
therefore gives surjectivity on compatible families. The whole character is trivial
exactly on the elements acting trivially on all the prime-to-characteristic roots of
`t`. Clause 4 and injectivity of restriction identify this kernel with the trace of
wild inertia. The induced continuous bijection from the compact quotient to the
Hausdorff inverse limit is an isomorphism of topological groups.

For conjugation by an arbitrary Galois element `g`, evaluate the formula for
`τ = g σ g⁻¹` at `g(r)`. Comparing `τ(g(r))` with `g(σ(r))` and cancelling the
nonzero root `g(r)` gives the required action on the component. On the Weil side,
`localProjection` maps degree-zero elements into Galois inertia, with a continuous
section given by `localInertiaInclusion`. Composing the character with this projection
gives the Weil action formula and has kernel the preimage of wild inertia on Weil
inertia. The same compact-to-Hausdorff comparison applies. Multiplicativity of
`localProjection` carries the Weil conjugation identity to the Galois one.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*, (2.1.1), p. 151. Registered as `laumon-1987-fourier-weil`, SHA-256 `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.
- J.-P. Serre, *Local Fields*, IV §2, Proposition 7 and Corollaries 1–4, pp. 67–68, describes the finite tame character and the first lower ramification subgroup. Registered as `serre-1979-local-fields`, SHA-256 `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.
