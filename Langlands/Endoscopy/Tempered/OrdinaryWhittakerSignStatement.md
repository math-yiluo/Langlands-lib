# The norm product in the change of splitting

`Langlands.Endoscopy.Tempered.OrdinaryWhittakerSignStatement` derives the first-factor comparison used in AGIKMS, Appendix D, proof of Lemma D.3.1 (pp. 186–187), for an ordinary Lie algebra diagram. It uses the form and Whittaker vector on the simply connected cover.

Take a nonarchimedean local field of characteristic zero, its algebraic closure, and an ordinary context `C` with connected reductive quasi-split group and affine pinned torus on the cover. Let β be bracket-invariant on the geometric Lie algebra of the cover. Assume a rational vector whose extension \(Y\) lies in the sum of the opposite simple root spaces and satisfies \(\beta(X_a,Y)=1\) for every pinned simple vector. There are units \(b_i=\beta(H_i,H_i)/2\), with \(H_i\) the tangent of the coroot, and a rational pinning with vectors \(b_a X_a\).

Replace the splitting of the cover in `C` by that pinning. For a diagram and factor choice `c` in the new context, assume a Galois-compatible root datum, χ-data, and detection of the roots of `RH` among the roots `R` by triviality of `c.sT` on their coroots. There is a function on the character lattice of the simply connected torus taking the values \(b_i\) under every root transport. Evaluated on the pullbacks of roots \(\alpha\) of the diagram, its values \(b_T(\alpha)\) belong to \(F_{\pm\alpha}^\times\).

For each symmetric Galois orbit in \(R\setminus R_H\), take the representative `O.out`. Give the orbit sign +1 when \(b_T(\alpha)\) is a norm from \(F_\alpha\) to \(F_{\pm\alpha}\), and −1 otherwise. Write ε for their product. On the same diagram with the original splitting, there exists a factor choice with the same a-data and dual character and first factor \(I_0=I\varepsilon\), where \(I\) is the first factor of `c`. For arbitrary nonzero complex factors \(L,w\),

\[
 \frac{L(I_0w)^{-1}}{(Iw)^{-1}}=L\varepsilon.
\]

This isolates the dependence on the splitting. The value of the Whittaker normalization multiplier \(L\) and the common factor \(w\) are left open.
