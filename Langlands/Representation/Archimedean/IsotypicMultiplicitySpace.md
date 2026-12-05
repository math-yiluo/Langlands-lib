# The Hilbert multiplicity space of a matrix type of a subgroup

Module `Langlands.Representation.Archimedean.IsotypicMultiplicitySpace` (namespace
`Langlands.Archimedean`). For a representation `π` of a group `G` and a finite-dimensional matrix
representation `τ` of a subgroup `K`, it realizes the space of `K`-intertwiners from `τ` to `π`
as a closed subspace of the Hilbert sum `E^d`, lets a group `A` whose image commutes with `K`
act on it, and gives sufficient conditions for this action to be unitary, jointly continuous
and topologically irreducible. The action is unitary if `π` preserves inner products on
`j(A)`. It is jointly continuous if `π` is jointly continuous and `j` is continuous. The
topological irreducibility theorem assumes that `E` is complete, `π` is topologically
irreducible and unitary on `K`, `τ` is unitary and irreducible, `G = j(A) K`, and the
multiplicity space is nonzero. None of these conditions is claimed to be necessary. The exact
statements are listed below.

## Setting

`π : G →* (E →L[ℂ] E)` is a representation of a group `G` on a complex inner product space `E`,
`K : Subgroup G`, and `τ : K →* Matrix (Fin d) (Fin d) ℂ`. Irreducibility of `τ` is the
hypothesis `hτi` that every subspace of `Fin d → ℂ` stable under all `τ k` is `⊥` or `⊤`;
unitarity of `τ` is `hτu : ∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ`; unitarity of `π` on `K` is
`hu : ∀ k v w, ⟪π k v, π k w⟫ = ⟪v, w⟫`. For the action, `j : A →* G` is a group homomorphism
with `hcomm : ∀ a k, j a * k = k * j a`.

## Statements

- `multiplicitySpace π K τ : Submodule ℂ (PiLp 2 (fun _ : Fin d => E))`: the tuples `(x_i)` with
  `π(k) x_j = ∑_i τ(k)_{ij} x_i` for all `k ∈ K` and all `j` (`mem_multiplicitySpace_iff`).
- `isClosed_multiplicitySpace`: it is closed; so it is complete when `E` is (instance).
- `multiplicitySpaceEquiv π K τ`: a linear equivalence with the Library's space
  `intertwiners π K d τ` of linear maps `T : (Fin d → ℂ) →ₗ[ℂ] E` with
  `T (τ k *ᵥ v) = π k (T v)`. A tuple goes to `v ↦ ∑_i v_i • x_i`
  (`multiplicitySpaceEquiv_apply`); an intertwiner goes to its values `T(e_i)` on the standard
  basis.
- `diagonalOperator T`: the operator `(x_i) ↦ (T x_i)` of `PiLp 2 (fun _ : Fin d => E)`;
  `diagonalOperator_mem`: it preserves the multiplicity space if `T` commutes with every
  `π k`, `k ∈ K`.
- `multiplicityAction π K τ j hcomm : A →* (multiplicitySpace π K τ →L[ℂ] multiplicitySpace π K τ)`:
  `a` acts by `(x_i) ↦ (π(j a) x_i)` (`multiplicityAction_apply`).
  `multiplicityAction_commute` records `π k (π (j a) v) = π (j a) (π k v)`.
- `inner_multiplicityAction`: the action preserves inner products if every `π (j a)` does.
- `isContinuousRepresentation_multiplicityAction`: if `(g, v) ↦ π g v` is jointly continuous
  (the Library's `IsContinuousRepresentation`) and `j` is continuous, then so is
  `(a, x) ↦ multiplicityAction a x`.
- `natCast_mul_inner_apply` (**orthogonality of the coordinates**): if `hu`, `hτu`, `hτi` hold and
  `x, y` lie in the multiplicity space, then `d · ⟪x_i, y_l⟫ = if i = l then ⟪x, y⟫ else 0`.
- `coordinateClosure π K τ Y`: for a subspace `Y` of the multiplicity space, the closed span in
  `E` of all coordinates `x_i`, `x ∈ Y`. Auxiliary statements: `coord_mem_coordinateClosure`;
  `map_mem_topologicalClosure` (a continuous operator preserving a subspace preserves its
  closure); `coordinateClosure_invariant` (if `Y` is `A`-invariant and every `g ∈ G` is a
  product `j a * k`, the closed span is `π(G)`-invariant); `coordinateClosure_le_orthogonal`
  (if `hu`, `hτu` and `hτi` hold, `d ≠ 0` and every element of `Y` is orthogonal to every
  element of `Y'`, then `coordinateClosure π K τ Y ≤ (coordinateClosure π K τ Y')ᗮ`);
  `eq_bot_of_coordinateClosure_eq_bot` (if the closed span of the coordinates of `Y` is `⊥`,
  then `Y = ⊥`).
- `isTopologicallyIrreducible_multiplicityAction` (**main theorem**): let `E` be complete, `π`
  topologically irreducible (the Library's `IsTopologicallyIrreducible`: `E ≠ 0` and every
  closed `π(G)`-invariant subspace is `⊥` or `⊤`), assume `hu`, `hτu`, `hτi`, that every `g ∈ G`
  is `j a * k` with `a ∈ A`, `k ∈ K` (`hgen`), and that the multiplicity space is nonzero. Then
  `multiplicityAction π K τ j hcomm` is topologically irreducible.

No compactness of `K`, continuity of `τ` or integration is used: irreducibility and unitarity of
`τ` replace the Schur orthogonality relations.

## Proof

- Closedness: the multiplicity space is the intersection over `k` and `j` of the zero sets of
  the continuous maps `x ↦ π k (x_j) - ∑_i τ(k)_{ij} • x_i`.
- The equivalence: `T(τ(k) v) = ∑_j v_j ∑_i τ(k)_{ij} x_i = ∑_j v_j π(k) x_j = π(k) T(v)` by
  exchanging the two sums; conversely `T(e_j)` satisfies the defining identity because
  `τ(k) e_j = ∑_i τ(k)_{ij} e_i` is the `j`-th column.
- Orthogonality of the coordinates: the matrix `B_{il} = ⟪x_i, y_l⟫` satisfies `B = τ(k)ᴴ B τ(k)`
  for every `k` (unitarity of `π(k)` and the defining identities of `x` and `y`), hence commutes
  with every `τ(k)` since `τ(k) τ(k)ᴴ = 1`. By the Library's Schur lemma
  `exists_eq_smul_one_of_commute`, `B = c • 1`, and `⟪x, y⟫ = ∑_m B_{mm} = d · c`.
- Irreducibility: let `Y` be a closed `A`-invariant subspace of the multiplicity space. The closed
  span `Z(Y)` of its coordinates is `π(K)`-invariant (the coordinates of `π(k) x_i` are
  combinations of the `x_l`) and `π(j(A))`-invariant (the coordinates of `a · x` are the
  `π(j a) x_i`), hence `π(G)`-invariant by `hgen`. So `Z(Y)` is `⊥` or `⊤` by irreducibility of
  `π`. If `Z(Y) = ⊥`, every coordinate of every `x ∈ Y` vanishes and `Y = ⊥`. If `Z(Y) = ⊤`, the
  orthogonality of the coordinates gives `Z(Yᗮ) ≤ Z(Y)ᗮ = ⊥` (as `d ≠ 0`, which holds because
  the multiplicity space is nonzero), so `Yᗮ = ⊥` and `Y = ⊤` because `Y` is closed, hence
  complete. Invariance of `Yᗮ` is not needed.

## Provenance

This is derived content: the elementary linear algebra behind the decomposition of an
irreducible unitary representation of a product `A × K` with `K` compact as an outer tensor
product. In the finite-dimensional setting, `Hom_K(τ, π)` is the multiplicity space of `τ` and
the commutant of `π(K)` acts on it; the orthogonality of coordinates is Schur's lemma for the
matrix of inner products. The realization by coordinate tuples in `E^d` is chosen so that the
multiplicity space of a `K`-type, for `G` a product of real groups with all factors but one
compact, can be compared with spaces of `K`-intertwiners from a finite-dimensional
representation of the compact factors, whose elements are determined by their values on a
basis.

A related abstract result in the Library is
`Langlands.TraceFormula.L2Factorization.multiplicitySpace_irreducible` (module
`Langlands.TraceFormula.L2Factorization.MultiplicitySpace`): there the multiplicity space is the
set of values at a fixed unit vector of the bounded intertwiners from an irreducible invariant
subspace `W` of the same Hilbert space, and irreducibility is with respect to a set of commuting
operators. The present module needs no such subspace `W`: `τ` is any irreducible unitary matrix
representation, and the multiplicity space is defined by coordinates.
