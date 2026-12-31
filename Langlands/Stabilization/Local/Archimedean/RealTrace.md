# Symmetric local trace expansion on a real torus chart

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* II, IX.8.4, printed pp. 1118–1124, state the proposition on p. 1120. `RealTraceStatement` treats the local chart step in its proof. It uses the real component and regular generators of `RealKData.Torus`, the discrete formula quoted there from [62], proposition 2, and the estimates for the recursion (4)–(6).

## Tests, measures and geometry

`CompactTranslates` supplies a compact group and the action of its square on the ambient tests, intended as left and right translations with inverse in the appropriate slot. `classes` consists of quotient classes admitting a representative for which the span of these translates is finite dimensional over $\mathbb C$. This is the $K$-finite restriction on $f$.

Use an exponential coordinate chart $T$ on the torus quotient, trivializing the inverse-character line. Thus the scalar function $\varphi$ represents a test satisfying $\varphi(t^{-1}\gamma t)=\omega(t)\varphi(\gamma)$ before passage to coordinates. `Aux` takes smooth functions of compact support inside the regular domain in these coordinates. `Chart` supplies the discriminant in the chart, the fixed quotient measure $\mu$ and measure-preserving changes $x\mapsto gx$ indexed by the finite nonempty normalizer quotient, with phases $\omega_g$. The formal assumptions use only the stated covariance and a finite family of such transformations. They need no choice of a group law on the indices. The ordinary weighted value is `T.ordinary f x`, obtained from the ordinary invariant distribution on the transferred generator at $x$. On points with $gx$ in the chart the assumed covariance is $I(f,gx)=\omega_g^{-1}I(f,x)$.

The pairing and symmetrization of pp. 1120–1121 are
\[
 J(\varphi,f)=\int \varphi(x) I(f,x)\,d\mu(x),\qquad
 \varphi_{\rm sym}(x)=|N|^{-1}\sum_{g\in N}\omega_g^{-1}\varphi(gx).
\]
Assume integrability of the original product. The first conclusion is $J(\varphi_{\rm sym},f)=J(\varphi,f)$, where `symPairing` uses the displayed formula directly.

## Discrete input and elliptic conclusion

For each discrete pair $b$, `TraceExpansion` supplies `TraceRecursion` data, a top ambient index and a controlled map into its torus tests. The test at the top is identified by an injective evaluation map with $\overline{\varphi_{\rm sym}}$. With $I'_b$ the computed `TraceRecursion.value` at this top index and $c_b$ the discrete scalar for the fixed measures, put
\[
 d_b(\varphi,y)=c_b\overline{I'_b(\overline{\varphi_{\rm sym}},y)}.
\]
The input `DiscreteFormula` is the identity on p. 1121 for the symmetrized test,
\[
 J(\varphi_{\rm sym},f)=\sum_b \int d_b(\varphi,y)\chi_b(f,y)\,d\nu_b(y).
\]
Here and below products are integrable and series use `HasSum`. The characters are evaluations on constant terms as in `AffineSpectrum`. The data include its induction and symmetry laws, finite fibers and measure-preserving coordinates, with the additional condition that the coordinate maps are affine isometries. The input `Bounds` for each recursion includes the weighted character estimate, lift estimate and comparison for descent. We assume bounded character approximation as in `AffineSeparation`, positivity of the affine measures on nonempty open sets, Borel compatibility and integrability of some inverse polynomial weight on each space.

`elliptic` applies `Decomposition.convert` to $d$. The conclusion `Solution` and its uniqueness are for a family $v_i(\varphi,x)$ indexed by elliptic pairs and affine spaces.

* Conditions (i)–(ii) use `TraceControl.Rapid`. Each family is smooth in the spectral variable, and for each weight $N$ and derivative order $n$ there are $d$ and $p$ independent of $\varphi$ such that
\[
 \delta(\varphi)^d(1+\|x\|)^N\|D_x^n v_i(\varphi,x)\|\le p(\varphi).
\]
Here $\delta$ is the infimum of the chart discriminant on the closed support, with value one on the empty support. Positivity and an upper bound are hypotheses. `Semi` generates finite nonnegative linear combinations of suprema of fixed directional derivatives, whose nonnegativity is included in the chart data. Derivatives vanish off the support, so the full coordinate space can be used for the supremum.
* Condition (iii) uses `AffineSpectrum.Symmetric`. For $g\tilde\sigma=r\tilde\sigma_g$, the linear character normalization gives $v_i(\varphi,x)=r^{-1}v_{gi}(\varphi,gx)$. Indeed, IX.5.6 (1), p. 1071, transports the entire distribution and volume I, IV.1.2, pp. 427, 429 and IV.1.4 (2), p. 433 give linearity of the trace. The bilinear pairing therefore uses the inverse of the representative scalar here. The printed (3) has $r$ and agrees for choices with $r^2=1$ throughout.
* Condition (iv) is $J(\varphi,f)=\sum_i\int v_i(\varphi,x)\chi_i(f,x)\,d\mu_i(x)$ for each $K$-finite class.

The statement uses `TraceEstimatesStatement`, `TraceRecursionStatement`, `AffineSpectrumStatement` and `AffineSeparationStatement` as explicit premises. It concerns a chart with these data and does not construct the trivialization, prove the input formula of [62], or glue different charts by a partition of unity.
