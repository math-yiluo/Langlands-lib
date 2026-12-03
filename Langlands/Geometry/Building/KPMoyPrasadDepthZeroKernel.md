# The strict positive group and the depth-zero reduction kernel

`unramifiedPositivePoints_eq_moyPrasadPlus` applies the radical preimage theorem over the maximal unramified integers to the base change of the specified depth-zero model. The scalar extension of the supplied reductive quotient has the unipotent radical of the extended special fibre as its kernel.

`exists_pos_depth_of_unramifiedPositivePoint` extracts an individual positive depth from the directed union upstairs and applies the integral-point comparison there.

`positivePoints_eq_minimalCongruentMoyPrasadPlus` then uses the descent of the radical preimage. Upstairs and downstairs, the subgroup supremum over strictly positive depths is a directed union because the filtrations are decreasing. At each such depth, membership after scalar extension is equivalent to membership over the base field by the integral-point comparisons for the smooth Moy–Prasad model. Taking the union proves the equality in Kaletha–Prasad (2023), §13.2.6, p. 470, using Corollary 8.5.13 over the maximal unramified field.
