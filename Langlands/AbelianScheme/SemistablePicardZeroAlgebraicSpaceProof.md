# The semistable Picard identity component as an algebraic space

`semistablePicardZeroAlgebraicSpace` proves
`SemistablePicardZeroAlgebraicSpaceStatement`.

Let `V` be a discrete valuation ring and `x : X ⟶ Spec V` a semistable
curve. Then there are:

- an fppf sheaf `H` on schemes over `Spec V`;
- a presheaf `G` of commutative groups with an isomorphism
  `ι : G ⋙ forget ≅ H`;
- a morphism `ψ : H ⟶ Pic_{X/V}`.

These satisfy six conditions:

1. `ψ` is an open immersion.
2. On `T`-points, `ψ ∘ ι` is a homomorphism into the Picard group law.
3. `H` is an algebraic space.
4. The diagonal of `H` is a closed immersion.
5. `H` has an étale surjective atlas by a scheme that is smooth and
   quasi-compact over `Spec V`.
6. Every scheme representing the restriction of `H` along a field point
   `Spec K ⟶ Spec V` is connected.

## Proof

The proof applies `semistablePicardZeroAlgebraicSpace_of_separated` to
`semistablePicardZeroSeparated`.

The reduction takes `H` to be the open fibrewise identity subgroup of the
smooth relative Picard algebraic space. That subgroup has a smooth affine étale
atlas over `Spec V`, hence a quasi-compact one. Its pointwise subgroups carry
the commutative group law inherited from tensor product of line bundles.
Restriction over a field identifies it with the connected identity component
of the smooth field Picard scheme.

The closed diagonal theorem supplies separatedness. It works on a locally
noetherian scheme presentation and expresses each equalizer as the closed
triviality locus of a line bundle class that is of degree zero on every
component. Closedness then descends from the presentation.

## Sources

The theorem is the algebraic-space part of the assertion of Bosch,
Lütkebohmert and Raynaud, *Néron Models* (1990),
`bosch-lutkebohmert-raynaud-1990-neron-models`, §9.4, Theorem 1 (printed
p. 259, PDF p. 266). It uses the fibrewise formulation from §8.4 (printed
pp. 232–233, PDF pp. 239–240). The source proves the theorem with scheme
representability from §9.3, Theorem 7. The argument here is the
algebraic-space construction described above instead.
