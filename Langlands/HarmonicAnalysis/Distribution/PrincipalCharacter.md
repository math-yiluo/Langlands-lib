# Character descent through principal fibers

`Langlands.HarmonicAnalysis.Distribution.PrincipalCharacterStatement` concerns a continuous open map
\(\pi:G\times Y\to X\) with closed image. The groups are second countable, locally compact, Hausdorff and totally disconnected, with two-sided Haar measures. The spaces \(X,Y\) are locally compact, Hausdorff and totally disconnected. A closed embedding \(j:B\hookrightarrow G\) and a continuous left action \(\beta\) of \(B\) on \(Y\) describe the fibers. Two pairs have equal images exactly when the second is obtained from the first by
\[
  (g,y)\mapsto(gj(b),\beta(b^{-1})y).
\]
Left multiplication on the first factor intertwines with homeomorphisms \(\alpha(k)\) of \(X\). This specifies their action on the clopen image. No action law on its complement is required.

Fix a locally constant character \(\omega:G\to\mathbb C^\times\) and a finite-index subgroup \(N\le B\). The assertion is that a single complex-linear map from Schwartz–Bruhat tests on \(X\) to tests on \(Y\) has the following property for every \(y\in Y\). Its transpose maps the distributions supported on \(By\) and covariant under \(N\) with character \(\omega\circ j\) onto the distributions supported on \(\pi(G\times\{y\})\) and covariant under \(G\) with character \(\omega\). Covariance uses forward composition on tests, so for instance \(T(f\circ\alpha(k))=\omega(k)T(f)\). Support on a set means annihilating tests vanishing on the set. Neither orbit needs to be closed. Injectivity of the transpose is not asserted.

This internal formulation extends the setting of `SchwartzBruhat.principalProductAveraging` and `Distribution.principalDistributionDescent` to simultaneous induction and descent with character and orbit support. The distinction between the group describing fibers and the subgroup controlling covariance allows for the components of a centralizer in a conjugation slice.
