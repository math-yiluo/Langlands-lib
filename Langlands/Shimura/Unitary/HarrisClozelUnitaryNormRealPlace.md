# Real places for unitary twisted norms

`SignatureAdmitsUnitCircleRoot n p` requires positive dimension, at most one negative direction for the signature matrix, and either dimension at least three or definiteness. Under this condition `hasUnitCircleRoot_of_signature` gives an eigenvalue of absolute value one for every regular isometry of that form.

## Origin and proof

The criterion packages two consequences of the signature eigenframe lemmas. Separability gives a diagonalizing frame by `exists_eigenframe_of_isSemisimple`. In the definite case `normSq_eq_of_definite` gives squared norm one for every eigenvalue. Otherwise, if the first eigenvalue has squared norm different from one, `exists_hyperbolic_partner` puts every index with this property in a single pair. The three distinct indices 0, 1 and 2 cannot all belong to that pair.

`hasUnitCircleRoot_realFactorPoint_of_unitary` applies this argument to the signature charts, using regularity of the image and the signature adjoint formula. Suppose the twisted norm is regular and unitary. If the rank is at least three we use the distinguished chart. Otherwise we assume another real embedding exists and use its definite chart. In either case `exists_regularNormFixedField_realPlace_of_realFactorPoint` turns the resulting eigenvalue into a real place of the fixed field of the norm centralizer involution. This proves `exists_regularNormFixedField_realPlace_of_unitary`.
