# Signs of the absolute-value parameter on the roots of a similitude group

Module: `Langlands.BaseChange.Unitary.SimilitudeRootSigns`.

An unramified character `χ` of the torus has the absolute-value parameter
`T.mu χ τ = log ‖χ(τ(ϖ))‖ / log q` on cocharacters `τ` (`TorusCoordinates.mu`). This module
shows that, for the root data of a similitude group or of one of its standard Levi subgroups
attached to the matrix entries (`HasMatrixRootData`), antidominance of `χ` makes the
parameters of the diagonal positions decrease along every positive matrix entry.

## Torus coordinates and root data

- `TorusCoordinates.mu_add`, `muHom`: `mu χ` is additive on cocharacters.
- `toMonoidHom_eq_of_valuation_eq`, `mu_toAdd_valuation`: an unramified character depends only
  on the valuation of a torus element.
- `mu_action_of_mem_absoluteStabilizer`: Weyl elements stabilizing `|χ|` preserve `mu χ`.
- `RootData.root_reflection`, `RootData.mu_reflection`: the effect of a simple reflection on
  roots and on `mu χ`.

## Positions and matrix charts

`indexConj (w, i) = (bar w, rev i)` is the involution of matrix positions. A `MatrixChart B`
combines a torus chart of Borel data `B` (`SimilitudeTorusLattice`) with a matrix model given
by a homomorphism to the similitude group; `fullMatrixChart` and `leviMatrixChart P` are those
of the similitude group and of its standard Levi subgroups. For a matrix chart `M`:

- `weylIndexPerm x` is the permutation `(w, i) ↦ (w, weylPerm x w i)` of positions, which
  commutes with `indexConj`;
- `basisVector z` is a cocharacter whose lattice orders are the indicator of `z` minus the
  indicator of `indexConj z` (`latticeOrd_basisVector`), with
  `basisVector (indexConj z) = -basisVector z`, and the Weyl action moves basis vectors along
  `weylIndexPerm` (`action_basisVector`);
- `lambda χ z = mu χ (basisVector z)` is the parameter of a position, odd under `indexConj`
  and invariant under the stabilizer of `|χ|` (`lambda_weylIndexPerm`);
- `rootPairing χ f = Σ_z f (basisVector z) · lambda χ z` pairs an integer function on
  cocharacters with the parameters; on the weight of an entry `(w, i, j)` it equals
  `2 (lambda χ (w, i) - lambda χ (w, j))` (`rootPairing_entryWeight`).

## Main results

- `two_mul_rootPairing`: for a root `α_i` of root data `R`,
  `2 · rootPairing χ α_i = mu χ (α_i^∨) · Σ_z α_i(basisVector z)²`, obtained by comparing the
  pairing with its image under the reflection `s_i`.
- `exists_height`: there is a cocharacter whose orders are `rev i - i` in every component; it
  is used as a height function on positive roots.
- `exists_entry_root`: under `HasMatrixRootData`, every root is the weight of a positive matrix
  entry.
- `rootPairing_root_nonneg`: if `χ` is antidominant, every root pairs nonnegatively with the
  parameters. Simple roots are handled by `two_mul_rootPairing`; a non-simple root is a sum of
  two roots of smaller height, and the proof is by induction on the height.
- `lambda_le_of_isPositiveEntry`: if `χ` is antidominant, then
  `lambda χ (w, j) ≤ lambda χ (w, i)` for every positive entry `(w, i, j)`.

## Provenance

For an antidominant unramified character of a split torus, the exponents of `|χ|` are
ordered along the positive roots; Labesse uses this ordering when he passes to the Levi
subgroup attached to `|χ|` (Duke Math. J. 61, 1990, proof of Proposition 8, pp. 525–526). The
Library's `RootData` axioms do not include generation by simple reflections, so the proof goes
through the explicit pairing with the position parameters and an induction on the height of
roots.
