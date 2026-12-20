# Regular elliptic representatives of Fourier germs

`EllipticDensity.regular U` is the subspace of a given cuspidal space of Schwartz–Bruhat tests on $V$ supported in $U\cap\mathrm{ell}$. Here `ell` is an open set, intended as the regular elliptic locus, and every test supported there must be cuspidal. The linear map $H$ on the cuspidal space models the germ of the Fourier transform. The construction gives a sufficient criterion for the approximation used in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, I.4.1(2), pp. 74–75, and I.4.12, p. 100. It treats neighborhoods of zero intersected with the regular elliptic locus. I.4.1 also allows more general open sets dense near zero.

For each algebraic linear functional $l$ on the value space $E$, `EllipticDensity` assumes a function $d_l$ such that for every cuspidal test $f$ the product $d_l f$ is integrable over `ell` for the specified measure and

$$l(Hf)=\int_{\mathrm{ell}}d_l(x)f(x)\,d\mu(x).$$

This formula on cuspidal tests is a substantive analytic input. In the intended application it requires control of the Fourier transforms of germ distributions and the vanishing of the nonelliptic contribution on cuspidal tests. The formula makes no assertion about values of the density outside `ell`.

`local_mem` works on a second countable, locally compact, zero-dimensional space with its Borel structure. Suppose $f$ is cuspidal and supported in $U$. Exhaust `ell` by compact sets and enlarge each to a clopen set inside `ell`. Cutting $f$ by their indicators gives regular tests supported in $U$. If $l$ kills their image and that of every other such regular test, dominated convergence with bound $|d_l f|$ gives $l(Hf)=0$. The double annihilator criterion puts $Hf$ in the image of `regular U` exactly.

For `approximate`, take a topological vector space with continuous scalar action and a unit $s$ whose powers tend to zero. Assume $E$ is finite-dimensional, dilation $f(x)\mapsto f(s^{-1}x)$ preserves the cuspidal space and on $H$ induces an injective endomorphism $D$. For any neighborhood $U$ of zero, compactness of the support and the tube lemma give eventual support in $U$ after iterating the dilation. Thus $D^nHf$ is eventually in $W=H(\mathrm{regular}\ U)$. The subspace of vectors whose entire forward orbit lies in $W$ is preserved by $D$. On this subspace injectivity gives surjectivity, so any vector whose orbit eventually stays in $W$ belongs to $W$. This proves the existence of one test $g$ in `regular U` with $Hg=Hf$, with no invariance assumption on $U$.
