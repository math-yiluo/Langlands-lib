# Translation of polynomials on the Cartan dual

For a linear form \(\nu\), `symmetricTranslate` pulls a polynomial on the dual back by \(\Lambda\mapsto\Lambda+\nu\). It sends the generator attached to \(h\) to that generator plus the scalar \(\nu(h)\). The universal property of the symmetric algebra proves the evaluation formula by checking it on generators. Over an infinite field, `symmetricPolynomial_ext` shows that all evaluations determine the polynomial, using multivariate polynomial coordinates of a basis.

Translation preserves the degree bound and the component in the highest allowed degree. On a generator product, `degreePolynomial` replaces each translated factor by a term linear in the degree variable and a constant. Induction on the product shows that the coefficient at the original degree is its unchanged homogeneous term, and all higher coefficients vanish. Linearity gives the claim for the full filtered subspace.
