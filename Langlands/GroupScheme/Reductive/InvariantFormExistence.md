# Existence of invariant forms on split reductive Lie algebras

Let `k` be a field of characteristic zero and `G` an affine group scheme over `k`, locally of
finite type, with a split pinning `p` (so `G` is connected reductive with split maximal torus
`p.torus`). The module proves that `Lie(G)(k)` carries a symmetric nondegenerate bilinear form
invariant under the adjoint action of `G(k)`.

This is the familiar fact that a reductive Lie algebra in characteristic zero has an invariant
nondegenerate symmetric form (for semisimple Lie algebras, the Killing form; in general a sum of
the Killing form of the derived algebra and any nondegenerate form on the centre). The proof here
avoids the Killing form and the decomposition into centre and derived algebra: it builds the form
on the toral part first and extends it.

## Declarations

- `exists_invariantForm [CharZero k] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (p : SplitPinning G)`: there is `B : LinearMap.BilinForm k (Additive (lieKernel G k))` with
  `B.IsSymm`, `B.Nondegenerate`, and `B (adjoint G k g x) (adjoint G k g y) = B x y` for all
  `g : AffinePoints G k` and all `x y`.

## Proof

Let `X` be the character lattice of `p.torus`. It is a free `ℤ`-module of finite rank because the
torus is split (`TorusSurjectionIsogenySection.characterLattice_free_finite`); choose a basis `b`.
The Weyl group `W` of the root datum `p.rootDatum` is finite, since the root datum has finitely many
roots (`Ngo.finite_weylGroup`), and it acts on `X` through the weight action
`w ↦ w.weightEquiv` (`RootPairing.Equiv.weightHom` restricted to `W`).

The averaged form `q = AveragedForm.averagedForm b ρ k` on `Hom(X, k)`,
`q(U, V) = ∑_{w ∈ W} ∑_j U(w b_j) V(w b_j)`, is symmetric, Weyl invariant, and nondegenerate since
`k` has characteristic zero (`AveragedForm.averagedForm_isSymm`, `averagedForm_invariant`,
`averagedForm_nondegenerate`). By `InvariantFormExtension.exists_invariantForm` it is the toral
restriction of a symmetric nondegenerate form `B` on `Lie(G)(k)` invariant under `Ad(G(k))`; the
remaining conclusions of that theorem (bracket invariance and the toral values) are discarded.
