# From λ-adic cohomology of a Harris CM level to special unitary cohomology

`cmHarrisLambdaCohomologyMatsushima` proves
`CMHarrisLambdaCohomologyMatsushimaStatement` in
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. Assume that \(A\) is a
division algebra, that \(n\ge 3\) or there is a second real place, and
that \(\rho\) is absolutely irreducible of regular highest weight.
Nonzero \(H^i(S_U\times_F\bar F,W)_\lambda\) then gives nonzero relative
cohomology in degree \(i\) for the distinguished \(SU(n-1,1)\).

The proof applies `cmHarrisLambdaCohomologyMatsushima_of_inputs` from
`HarrisTaylorCMMatsushimaInputs` with four theorems.

1. `cmHarrisComplexUniformization` identifies the complex points at level
   \(U\) with copies of the analytic double quotient indexed by a finite
   set \(I\) of classes of forms. The identification respects the tower maps
   (Harris–Taylor, §III.1, pp. 91–92).
2. `cmHarrisLambdaBettiComparison` uses this uniformization to identify
   the underlying vector space of `cmHarrisLambdaCohomology` with
   \[
   K_\lambda\otimes_K (I\to B^i),\qquad
   B^i=H^i(\mathrm{Sh}_U(\mathbf C),\mathcal W).
   \]
   Both derived-category universes are unchanged. If \(B^i\) were zero,
   the product and its scalar extension would both be zero.
   `nontrivial_of_nontrivial_baseChange_pi` thus gives nonvanishing of
   `cmHarrisBettiCohomology` over \(K\). This allows the proof to choose
   an embedding \(K\hookrightarrow\mathbf C\) at this point.
3. `cmHarrisBettiMatsushima` finds a compact quotient contributing in
   degree \(i\) and applies Matsushima's formula componentwise on the
   multiplier-one group (Borel–Wallach, VII.5.2). A character inverse to
   a contributing coefficient weight restores the split central direction.
   This gives an irreducible admissible essentially unitarizable module
   for the real similitude group with nonzero cohomology after tensoring
   with \(\mathbf C\otimes_K W\). This is the nonvanishing consequence
   needed from the formula used by Kottwitz (1992), p. 655.
4. `cmHarrisMatsushimaRealReduction` uses the rank or real-place
   hypothesis and the hypotheses on \(\rho\). It restricts a cocycle
   to the distinguished Cartan complement and projects to an irreducible
   admissible constituent \(X\) and a finite-dimensional irreducible
   coefficient factor \(F_c\) of regular highest weight. The multiplier
   is one on the special unitary group, so \(X\) is unitarizable.
   Wigner's Casimir comparison and the relative Laplacian calculation
   (Vogan–Zuckerman, Proposition 5.4(c)) give a nonzero class in
   \[
   H^i(\mathfrak{sl}_n(\mathbf C),\mathfrak k;\,X\otimes F_c),
   \qquad K_c=S(U(n-1)\times U(1)),
   \]
   where \(\mathfrak k\) is the complexified Lie algebra of \(K_c\).
