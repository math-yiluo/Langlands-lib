# Local trace Haar in central and special unitary Lie coordinates

`localSubspaceTraceForm` restricts the completed algebra's regular trace pairing to the scalar extension of a rational subspace. Its determinant in an extended rational basis is the scalar extension of the rational determinant, so rational nondegeneracy gives the Gram-normalized measure `localSubspaceTraceHaar`.

`localLieTraceHaar_eq_map_prod` expresses the local similitude Lie measure as the image under addition of the central and special unitary measures. The proof first identifies the normalization in `SimilitudeLocalLieHaar` with the Gram normalization for the restricted trace form of the completed algebra. It then uses bases extended from the two rational summands to transfer the rational block Gram determinant identity. `LocalGramProduct` turns that determinant factorization into the measure product.
