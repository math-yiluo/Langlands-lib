# The twisted comparison from MW X.8.1

`HeckeFromMWStatement` passes from the spectral stabilization theorem in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.8.1, p. 1241, to the Hecke space of Arthur, *The endoscopic classification of representations*, §3.2, pp. 134–137, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §4.2, pp. 88–90. It gives the comparison of Hypotheses 3.2.1 and 4.2.1 under the inputs below.

## Data and induction

Use a twisted diagram \(P\), its adelic endoscopic family \(B\), the discrete spectrum \(S\), the spectral norms \(N\) and the coefficient function \(d\). `ComparisonData` specifies a discrete model realizing \(S,N,d\), canonical trace class, a common test chart, inversion on the positive split centre, and compatibility of the Satake parametrization and central actions. It also requires the adelic endoscopic inputs, preservation of the spectral size, admissibility of the Hecke system and the ordinary diagram inputs.

For transfer the data include linked ordinary charts, identifications at each first source and Whittaker data with the Artin product law and the indicated finite sets of bad places. `orbital` obtains the rescaled orbital comparisons by recursion along the links. `product` applies the Whittaker product theorem to the corresponding torus root numbers.

The theorem takes the spectral stabilization and triplet descent theorems, the display realization theorem and its laws. The formula \(W\) of `Spectral.Theorem.Formula` is for \(B,d\) themselves. Its induction assumptions cover the geometric induction, weighted transfer and the spectral induction on proper terms. `Separation` allows both the case of empty exceptional sets with full multipliers and the exceptional case with restricted tests and local analysis. These hypotheses give the identity at every pair \((\nu,c^V)\). The conclusion retains the vanishing of both differences in \(W\) on the indicated outside-unit tests.

## The common comparison

`of_pairs` realizes the contributing pairs by compatible families and uses the canonical traces to bound the main and proper terms separately. Display realization gives linear forms \(L_s\) and their level expansions. The Hecke comparison then identifies the coefficients and the total trace, transports the transfers, and gives `P.Identity s (L s)` for every \(s\ge 0\). In particular the central subgroup is trivial, the central character is one and every Hecke test \(f\) admits transfers. For any system of matches \(g\),

\[
  L_s(f)=\sum_j \iota_j\,P.\mathrm{forms}(s)_j(g_j).
\]

The terms on the right are the ordinary residuals at the sites of \(P\). The identity includes vanishing outside the active list at a level and a finite level formula. `evaluation` identifies the same \(L_s\) with the sum at spectral radius \(s\), gives the sum over nonnegative radii and compares the separate pairs and shells on every applicable outside-unit test. `display` gives the joint trace decomposition on every admissible display. The outside-unit condition is additional to level bi-invariance.

`order_eq` computes the component order from the ambient model even if the index set is empty. It is two for the split and quadratic general linear models and one for the even orthogonal model. `Coefficients` records the corrected coefficient, equality with Arthur’s coefficient, the inverse component order times the Kottwitz–Shelstad coefficient, and the explicit weight of (3.2.6). The last identification uses the cyclic decomposition hypotheses of the diagram.
