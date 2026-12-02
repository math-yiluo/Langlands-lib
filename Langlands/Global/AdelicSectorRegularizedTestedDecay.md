# Tested decay of regularized sums with truncation weights on a sector

Delorme's Lemma 7.6 (P. Delorme, *On the spectral theorem of Langlands*, Advances in
Mathematics **426** (2023), 109107, journal p. 32) says that the regularized pairing
\(\omega^T_{P_0}(E(\lambda),\Phi)^Z\) of Theorem 7.1 (journal pp. 25–26), tested against a smooth
compactly supported function \(a\) on \(i\mathfrak a_P^*\) with support in \(H_c\), satisfies
\[
\lim_{T\to\infty}\int_{i\mathfrak a_P^*}a(\lambda)\,\omega^T_{P_0}(E(\lambda),\Phi)^Z\,d\lambda=0 ,
\]
the limit being taken, as defined on journal p. 31, as \(\lVert T\rVert\to\infty\) with \(T\) in
the sector \(d_{P_0}(T)\ge\delta\lVert T\rVert\) for a fixed \(\delta>0\). Delorme's proof cites
the definition of \(\omega^T_{P_0}\), the formula (7.12) (journal p. 25) and the rapid decrease of
the Fourier transform of a smooth compactly supported function on \(\mathbb R^n\).

The module `Langlands.Global.AdelicAffineRegularizedTestedDecay` proves this Fourier step for the
abstract finite sums `affineRegularizedSum` (`AffineRegularizedTestedDecayStatement`, proved by
`affineRegularizedTestedDecay`); there the at least linear growth of every Fourier phase in the
scale is a hypothesis (its hypothesis 7). The present module derives that hypothesis when the
weights are the coordinates of the truncation parameter that appear in the regularized cone
integrals: for a standard index \(Q\) and \(\alpha\in\Delta_Q\), the weight is
`weightCoordinate Q T α` \(=\varpi_\alpha(T)\), the coefficient of \(\check\alpha_Q\) in
\(T_Q=\sum_{\alpha\in\Delta_Q}\varpi_\alpha(T)\check\alpha_Q\), with \(\varpi_\alpha\) the
fundamental weight of \(\alpha\) (`ArthurRelative.weight`). These are the weights of
`UnitaryPairingExpansion.regularizedConeIntegral` in the module
`Langlands.Global.AdelicTruncatedEisensteinPairing`.

## Notation

The family `fam : StandardParabolicFamily F G` fixes a number field \(F\), a group scheme \(G\)
over \(F\), the maximal split torus \(T\) with real cocharacter space `V fam.T`
\(=\mathfrak a_0\), the cocharacter `fam.ν` used for the generic choice of positive roots
(`fam.generic`), the simple roots `simpleRelativeRoots fam.i fam.ν` \(=\Delta_0\) and relative
coroots `fam.coroots`. `Idx` is `StandardIndex F G fam.i fam.ν`; for an index \(Q\),
`fam.relativeSimpleRoots Q` \(=\Delta_Q\) is the finite set of simple roots of \(\Delta_0\) outside
`Q.1`.

For a real linear isomorphism `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` (a chart of \(\mathfrak a_0\)) and
\(\delta\in\mathbb R\), `fam.truncationSector eT δ` (module
`Langlands.Global.AdelicTruncationSectorGeometry`) is the set of \(t\in\mathbb R^m\) such that
`eT.symm t` lies in the real span of the coroots and
\(\delta\lVert t\rVert\le\alpha(\mathrm{eT}^{-1}t)\) for every \(\alpha\in\Delta_0\). Norms on
\(\mathbb R^m\) and \(\mathbb R^n\) are sup norms. The sector filter is
\[
l_\delta=\operatorname{comap}(t\mapsto\lVert t\rVert)\,\mathrm{atTop}\ \sqcap\
\mathcal P(\text{`fam.truncationSector eT δ`}),
\]
so a statement holds eventually along \(l_\delta\) when it holds for all \(t\) in the sector with
\(\lVert t\rVert\) large. `imaginarySlice x` is \((ix_1,\dots,ix_n)\in\mathbb C^n\) for
\(x\in\mathbb R^n\).

## Geometry of the sector

- `isClosed_truncationSector`: the sector is closed. It is the intersection of the preimage of the
  coroot span (a finite-dimensional, hence closed, subspace) with the closed sets
  \(\{t:\delta\lVert t\rVert\le\alpha(\mathrm{eT}^{-1}t)\}\), \(\alpha\in\Delta_0\).
- `exists_weightCoordinate_sector_lower`: for \(\delta>0\), an index \(Q\) and \(\alpha\in\Delta_Q\)
  there is \(c>0\) with \(c\lVert t\rVert\le\varpi_\alpha(\mathrm{eT}^{-1}t)\) for every \(t\) in
  the sector. Proof: the intersection \(S\) of the sector with the unit sphere is compact. For
  \(u\in S\) every simple root satisfies \(\alpha(\mathrm{eT}^{-1}u)\ge\delta>0\), so
  \(\varpi_\alpha(\mathrm{eT}^{-1}u)>0\) (`ArthurTruncation.characteristicWeight_pos`, which uses
  the genericity `fam.generic` of `fam.ν`). If \(S\) is empty, the sector contains no nonzero
  vector (a nonzero vector of the sector rescales into \(S\), the sector being stable under
  positive dilations by `smul_mem_truncationSector`) and \(c=1\) works, both sides vanishing at
  \(0\). Otherwise the continuous function \(u\mapsto\varpi_\alpha(\mathrm{eT}^{-1}u)\) attains a
  positive minimum \(c\) on \(S\), and linearity gives the bound for \(t\ne0\) from
  \(t/\lVert t\rVert\in S\).
- `exists_weightCoordinate_upper`: for an index \(Q\) and \(\alpha\in\Delta_Q\) there is \(B\) with
  \(\lvert\varpi_\alpha(\mathrm{eT}^{-1}t)\rvert\le B\lVert t\rVert\) for every \(t\in\mathbb R^m\)
  (the operator norm of the continuous linear functional \(t\mapsto\varpi_\alpha(\mathrm{eT}^{-1}t)\)).

## The statement

`SectorRegularizedTestedDecayStatement fam` quantifies over natural numbers \(m,n\), a chart
`eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)`, a finite type `I`, indices `q : I → Idx`, and:

- complex-linear forms `lin i α` on \(\mathbb C^n\) and complex constants `b i α`, for
  \(i\in I\) and \(\alpha\in\Delta_{q(i)}\); the affine evaluations are
  \(a_{i\alpha}(s)=\mathrm{lin}_{i\alpha}(s)+b_{i\alpha}\);
- coefficients `c i` \(:\mathbb C^n\to\mathbb C\), polynomials
  `p i` \(\in\mathbb C[X_\alpha:\alpha\in\Delta_{q(i)}]\), a set \(W\subseteq\mathbb C^n\) and a
  set \(U_0\subseteq\mathbb R^n\).

It sets
\[
f(T,s)=\texttt{affineRegularizedSum}\ a\ c\ \bigl(i,\alpha\mapsto\varpi_\alpha(T)\text{ relative to }q(i)\bigr)\ p\ s
=\sum_i c_i(s)\,\exp\Bigl(\sum_{\alpha}\varpi_\alpha(T)\,a_{i\alpha}(s)\Bigr)\,
  R\bigl(a_i(s),\,p_i(X+\varpi(T))\bigr),
\]
for \(T\in\) `V fam.T` and \(s\in\mathbb C^n\), where \(p_i(X+\varpi(T))\) is
`polynomialShift`, the translate of \(p_i\) by the weights, and \(R\) is
`negativeOrthantRegularizedIntegral`, the regularized integral over the negative orthant
\[
R(z,P)=\sum_k P_k\prod_\alpha\frac{(-1)^{k_\alpha}k_\alpha!}{z_\alpha^{k_\alpha+1}} .
\]
Its hypotheses are:

1. \(W\) is open;
2. every \(c_i\) is complex differentiable on \(W\);
3. every \(\mathrm{lin}_{i\alpha}\) is real on real vectors: the imaginary part of
   \(\mathrm{lin}_{i\alpha}(x)\) is \(0\) for \(x\in\mathbb R^n\subseteq\mathbb C^n\);
4. every \(b_{i\alpha}\) is purely imaginary;
5. every \(\Delta_{q(i)}\) is nonempty;
6. for every \(i\) there is \(x\in\mathbb R^n\) with \(\operatorname{Re}\mathrm{lin}_{i\alpha}(x)>0\)
   for every \(\alpha\in\Delta_{q(i)}\);
7. for every \(x\in U_0\), `imaginarySlice x` lies in \(W\) and \(a_{i\alpha}(ix)\ne0\) for all
   \(i,\alpha\).

The conclusion: for every \(\delta>0\) and every smooth (`ContDiff ℝ ∞`) compactly supported
\(\beta:\mathbb R^n\to\mathbb R\) whose topological support lies in \(U_0\),
\[
\int_{\mathbb R^n}\beta(x)\,f\bigl(\mathrm{eT}^{-1}t,\,ix\bigr)\,dx\longrightarrow0
\quad\text{along } l_\delta ,
\]
the integral being for Lebesgue measure on \(\mathbb R^n\) (`Fin n → ℝ` with its product
measure).

In Delorme's (7.12) the summand of a parabolic \(Q\) involves \(e^{\langle\cdot,T_Q\rangle}\) with
\(T_Q=\sum_{\alpha\in\Delta_Q}\varpi_\alpha(T)\check\alpha_Q\), and the affine evaluations play the
role of the coroot values \(\langle\lambda-\mu,\check\alpha_Q\rangle\). Hypothesis 5 excludes
summands with \(\Delta_Q=\emptyset\) (in Delorme's notation only \(Q=G\)); such a summand does not
depend on \(T\) and is not covered. Hypothesis 6 is the input that makes every phase oscillate:
the real-linear map \(x\mapsto(\operatorname{Re}\mathrm{lin}_{i\alpha}(x))_{\alpha}\) from
\(\mathbb R^n\) to \(\mathbb R^{\Delta_{q(i)}}\) meets the open positive orthant; it holds, for
example, when this map is surjective. The module does not derive hypothesis 6 from Weyl group
data or from the actual weak pairing. Hypothesis 7 is hypothesis 9 of
`AffineRegularizedTestedDecayStatement` for every test supported in \(U_0\); as explained in the
page of `Langlands.Global.AdelicAffineRegularizedTestedDecay`, it describes a sufficient subregion
of Delorme's set \(H_c\), not \(H_c\) itself.

## The proof

`sectorRegularizedTestedDecay` applies `affineRegularizedTestedDecay` with the parameter type
\(\mathbb R^m\), the filter \(l_\delta\), the scale \(r(t)=\lVert t\rVert\) and the weights
\(t_{i\alpha}(t)=\varpi_\alpha(\mathrm{eT}^{-1}t)\) relative to \(q(i)\). Hypotheses 1–4 and 7
pass through (hypothesis 7 together with \(\operatorname{tsupport}\beta\subseteq U_0\) gives
hypothesis 9 there), and the remaining hypotheses are checked as follows.

1. **Scale.** \(\lVert t\rVert\to\infty\) along \(l_\delta\), since \(l_\delta\) refines the
   comap filter.
2. **Linear bound on the weights.** With \(B_{i\alpha}\) from `exists_weightCoordinate_upper`,
   \(B=\sum_i\sum_\alpha\lvert B_{i\alpha}\rvert\) gives
   \(\lvert t_{i\alpha}(t)\rvert\le B\lVert t\rVert\) for all \(t\).
3. **Phase growth.** Fix \(\delta>0\). For every \(i\) choose \(x_i\) by hypothesis 6 and put
   \(y_i=(\lVert x_i\rVert+1)^{-1}x_i\); then \(\lVert y_i\rVert\le1\) and
   \(\rho_{i\alpha}=\operatorname{Re}\mathrm{lin}_{i\alpha}(y_i)
   =(\lVert x_i\rVert+1)^{-1}\operatorname{Re}\mathrm{lin}_{i\alpha}(x_i)>0\) by complex linearity.
   Choose \(\alpha_0(i)\in\Delta_{q(i)}\) by hypothesis 5 and \(c_{i\alpha}>0\) from
   `exists_weightCoordinate_sector_lower`, and put
   \(\kappa_i=c_{i\alpha_0(i)}\rho_{i\alpha_0(i)}>0\) and \(\kappa=\min_i\kappa_i\) (\(\kappa=1\) if
   `I` is empty). For \(t\) in the sector every term
   \(t_{i\alpha}(t)\rho_{i\alpha}\) is nonnegative, since \(t_{i\alpha}(t)\ge c_{i\alpha}\lVert t\rVert\ge0\),
   so
   \[
   \kappa\lVert t\rVert\le\kappa_i\lVert t\rVert\le t_{i\alpha_0(i)}(t)\,\rho_{i\alpha_0(i)}
   \le\sum_\alpha t_{i\alpha}(t)\rho_{i\alpha}
   \le\Bigl\lvert\sum_\alpha t_{i\alpha}(t)\operatorname{Re}\mathrm{lin}_{i\alpha}(y_i)\Bigr\rvert ,
   \]
   which is hypothesis 7 of `AffineRegularizedTestedDecayStatement` with the vectors \(y_i\),
   eventually along \(l_\delta\) because \(t\) eventually lies in the sector.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics **426** (2023),
109107: (7.9)–(7.12) and Theorem 7.1 on journal pp. 25–26, the sector limit on journal p. 31,
Lemma 7.6 on journal p. 32. The published PDF is `delorme-2023-spectral-theorem-langlands`,
SHA-256 `9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
