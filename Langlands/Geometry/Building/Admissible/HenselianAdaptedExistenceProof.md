# Adapted pairs over the maximal unramified field

`henselianAdaptedExistence` proves `HenselianAdaptedExistenceStatement`, the existence
assertion of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
14.8.4 (printed p. 508, PDF p. 539), over `K = F^ur`. For a closed immersion `f : G ⟶ H`
of `K`-groups with building data over the normalized valuation of `K`, and the split
component `aG` of `G`, some pair of enlarged points is adapted.

Kaletha–Prasad construct the pair by projecting from the building over a finite Galois
splitting field. The centralizers of the displayed maximal split tori give the two maximal
tori to split. The proof takes a common Galois splitting field
(`exists_common_finiteGalois_splitting`) and enlarges it
(`exists_galois_refinement_with_divisible_order`) so that the orders of the nonzero
elements of the initial splitting field are multiples of four in the new normalization.

Choose a special point in the source apartment over the maximal unramified field.
Use a Galois-compatible pinning of the upper source group retaining its specified
maximal torus. The subgroup fixing the initial splitting field fixes the upper
characters and supplies the divisibility of the orders of fixed coefficients.
The comparison of root values at the Chevalley origin,
`isSpecialPoint_scalarExtended_of_divisible_order`, shows that the image of the chosen
special point is special in the upper source apartment.

The image of the upper source point's norm-one stabilizer is bounded and fixes a
point in the complete root metric of the upper target building
(`exists_completeRootDistanceMetric`, `exists_enlargedStabilizer_le_comap_of_bounded`).
`HenselianAdaptedStatement` then gives a minimizing point in the lower target building
and adaptedness of the source point and the minimizer with zero central coordinates.

The scalar extension maps of the two groups over the enlarged field are those of
`galoisScalarExtension`. The theorem `henselianAdaptedExistence_of_henselianAdapted`
derives `HenselianAdaptedExistenceStatement` from `HenselianAdaptedStatement` and uses
no other hypothesis. `henselianAdaptedExistence` applies it to `henselianAdapted`, the
proof of `HenselianAdaptedStatement` in `Langlands.Geometry.Building.Admissible.HenselianAdaptedProof`.
