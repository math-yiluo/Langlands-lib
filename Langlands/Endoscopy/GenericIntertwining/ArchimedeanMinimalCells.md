# Jacquet families for a minimal refinement

This is a derived step for the archimedean induction in stages in AGIKMS, Theorem 1.8.1 and §§2.1–2.3. It obtains both Jacquet families and their compatibility from `CuspidalJacquetExistence` under explicit assumptions on the cells.

Let $P$ be a parabolic pair and $Q$ a minimal pair in its zero Levi. The structure `MinimalCells Q a c d ψ χ` requires minimality of $Q$ and generic cells $a,c,d$ for $Q,P,P.\mathrm{refinement}(Q)$ respectively. Each has a witnessing minimal pair. The outer and full cells use the same Whittaker subgroup and character $χ$. The full representative must equal the outer representative times the inner one. Conjugation by the outer representative must identify the restriction of $χ$ on the image of the inner domain with $ψ$ there.

## Minimality and inducing functionals

`minimal_refinement` proves minimality of the full pair. A self-adjoint Lie algebra element commuting with the refined split part lies in the outer Levi Lie algebra. Subtract its outer split projection. The remainder lies in the zero Levi, is self-adjoint and commutes with the inner split part. Minimality of $Q$ places it in the inner split part, giving the required decomposition.

`GenericCell.trivial_of_minimal` proves that a zero Levi element whose conjugate by the cell representative lies in the Whittaker subgroup is trivial. It belongs to the radical of the witnessing minimal pair by genericity. Compactness of the zero Levi places it in the fixed points of the Cartan involution, hence also in the opposite radical. Their intersection is trivial. Thus the equivariance test in `GenericCell.smooth_of_minimal` is automatic for any nonzero continuous linear form. The empty derivative word gives its seminorm estimate, and `smooth_witness` gives nonvanishing on a smooth vector.

## Product measure and heredity

`MinimalCells.product` uses the three opposite radicals to construct the product chart. `MinimalCells.fullCell` retains the full geometry and replaces the Haar measure on $d$ by the pushforward of the inner and outer product measure. `full_generic` verifies that this cell is still generic.

With the Borel measurable structure, assume `CuspidalJacquetExistence`, an irreducible unitary Hilbert representation $σ$ of the inner zero Levi and a nonzero continuous linear form $ℓ$ on its space. `MinimalCells.families` gives entire inner and full Jacquet families $L,Ω$ for $ℓ$, both nonzero at every parameter. Indeed, `GenericCell.family_of_minimal` uses cuspidality and discrete series for a minimal pair. The refined coefficient is again irreducible and unitary, so this applies a second time on `fullCell`. Finally `CellProduct.jacquetStages_normalized` gives `Nonempty (JacquetStages c χ σ x (L x).val Ω)` at every inner parameter $x$. No equality with the original measure on $d$ is assumed or concluded.
