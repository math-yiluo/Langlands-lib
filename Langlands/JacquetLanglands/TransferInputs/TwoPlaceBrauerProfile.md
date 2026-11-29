# Division algebras with prescribed invariants at two places

`exists_twoPlaceDivisionAlgebra` realizes the pair of opposite finite
Brauer invariants used in the two-place comparison of Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques*, §B.1, printed
pp. 78–82. Given two distinct finite places of a totally complex number
field and an invariant of order `n`, it constructs an actual central
division algebra of degree `n` with the specified invariants at the two
completions and split matrix charts at every other finite place.

`completionBrauerInvariant A v` is the local Brauer invariant, in
\(\mathbb{Q}/\mathbb{Z}\), of the Brauer class of the scalar extension
\(K_v \otimes_K A\) to the finite completion at \(v\).

The proof applies `numberFieldBrauerProfileRealization` to the function
supported on the two places with respective values `a` and `−a`.
Each completion has reduced degree `n` by scalar extension. At the two
chosen places the invariant isomorphism gives Brauer period `n`, so the
degree and period agree and all nonzero elements are units. The global
period divides the global degree and is a multiple of the first completed
period. It also equals `n`, which gives division over the number field.
At every other finite place the invariant vanishes. The neutral class
gives a matrix chart, and its size is `n` by comparing dimensions.
