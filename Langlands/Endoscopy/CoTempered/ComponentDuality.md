# Self-duality of both residual parameters

`ComponentDualityStatement` gives the two conjugate self-dualities used in the raw normalizations of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), Theorem 6.5.1, Step 3, and the gamma comparison of §7. This is a parameter consequence of `ComponentInducing`, the component analogue of `MainDiagram.ResidualDualityStatement`.

Take a component standard row on the common field and a compatible inducing realization. Its Arthur parameter for the inducing key and the ordinary parameter realized by the tempered tail together with the paired multisegment are conjugate self-dual. Both use the lift fixed by the realization. The Weil-group automorphism determined by this lift has inner square and hence acts involutively on representation classes. The automorphism is extended trivially over both copies of $\mathrm{SL}_2$ in the Arthur case and the single copy in the ordinary case.

The statement needs no choice of highly non-tempered summand. It provides `ResidualDual`, the first two conditions in `ResidualMatch`. Equality up to conjugation of infinitesimal parameters is a separate issue.
