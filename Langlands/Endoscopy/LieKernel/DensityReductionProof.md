# Joint Fourier densities from the densities of single orbits: the proof

The theorem `DensityReduction.densityReduction` proves [`DensityReductionStatement`](DensityReduction.md): `OrbitDensityStatement`, `LieTrace.OrbitalHoweStatement` and `OrbitalsStatement` together imply `DensityStatement`, in the same universe. The proof is the argument of Waldspurger 1995, VI.3, Lemme, assertions (i) and (iv), printed pp. 71–72, in the case $M=G$. There Corollaire IV.7 (p. 59) is applied to the tests invariant under the annihilator of a compact open subgroup. The Lean proof derives the needed finite expansion directly from the finite-dimensionality given by Howe's theorem.

Throughout, $G$ is connected reductive over a nonarchimedean local field $F$ of characteristic zero, $P$ is kernel data with coherent measures, $J_G(X,f)$ is the normalized orbital integral (`Kernel.J`), $\widehat f$ the Fourier transform `Kernel.hat`, $dZ$ the self-dual measure `Kernel.dx`, and $|D^G(Z)|^{1/2}$ the factor `lieDiscriminantFactor`.

## General lemmas

These hold on a locally compact, Hausdorff, totally disconnected space $X$ with a Borel measure $\mu$.

- `locallyIntegrable_of_integrable_mul`: if $f\theta$ is integrable for every Schwartz–Bruhat test $f$, then $\theta$ is locally integrable. Each point has a compact open neighbourhood $K$, and the test $\mathbf 1_K$ gives integrability on $K$.
- `eq_of_ae_eq_of_eventually`: let $\mu$ be positive on nonempty open sets. If $\theta=\rho$ almost everywhere on an open set $U$, and both are locally constant at $w\in U$, then $\theta(w)=\rho(w)$. Otherwise $\theta\neq\rho$ on a neighbourhood of $w$ in $U$, and that neighbourhood has positive measure.
- `eqOn_of_integral_eq`: uniqueness of densities. Let $\theta,\rho$ be locally integrable, zero off a set $R$ and locally constant at every point of $R$. If $\int f\theta\,d\mu=\int f\rho\,d\mu$ for all tests $f$ supported in an open set $U$, then $\theta=\rho$ on $U$. At points off $R$ both vanish. At $w\in U\cap R$, the Library's lemma `Distribution.ae_eq_of_density_eq_on_open` gives $\theta=\rho$ almost everywhere on $U$, and the previous lemma applies.

Two lemmas of linear algebra follow. Here $S$ is a complex vector space.

- `evaluation_surjective`: for a finite-dimensional space $W$ of linear forms on $S$, the evaluation map $S\to W^*$, $s\mapsto(\lambda\mapsto\lambda(s))$, is onto. Its range has trivial annihilator in $W$, hence is everything, since $W$ is finite-dimensional.
- `exists_generator_expansion`: let $(l_i)_{i\in I}$ be linear forms on $S$ spanning a finite-dimensional space. Then there are $n$, indices $y_1,\dots,y_n$ and vectors $f_1,\dots,f_n\in S$ with
  $$l_i(s)=\sum_{k=1}^n l_i(f_k)\,l_{y_k}(s)\qquad\text{for all }i\in I,\ s\in S.$$
  A basis $l_{y_1},\dots,l_{y_n}$ of the span is chosen among the $l_i$. By the previous lemma, the coordinate forms of this basis are evaluations at vectors $f_k$. So the $k$-th coordinate of $l_i$ is $l_i(f_k)$.

## Lemmas on orbital integrals

- `J_of_not_regular`: $J_G(X,f)=0$ when $X$ is not regular. This holds by the definition of `Kernel.J`.
- `exists_dual_J`: when the orbital integrals converge (`Kernel.Converges`), $f\mapsto J_G(X,f)$ is a complex linear form for each $X$. At a regular point this is the linearity of the convergent orbital integral. At other points the form is zero.
- `exists_orbit_rep`: there is a map $X\mapsto\operatorname{rep}(X)$ choosing one point in each orbit of $G(F)$. It is constant on orbits, and $\operatorname{rep}(X)$ is conjugate to $X$.

## The Howe expansion

`exists_expansion` is the central step. Its hypotheses are the following.

- $K$ is a set of points whose orbital integrals satisfy Howe finiteness, in the form of `LieTrace.HoweFinite`.
- $d$ is a function of two variables with three properties. Each $d(X,\cdot)$ vanishes off the regular locus and is locally constant at regular points. Moreover $f\,d(X,\cdot)$ is integrable and $J_G(X,\widehat f)=\int f(Z)\,d(X,Z)\,dZ$ for every test $f$ and every point $X$.
- $r$ is a compact open subgroup of the Lie algebra.

The conclusion gives finitely many points $Y_k$ and tests $f_k$ with
$$d(X,Z)=\sum_k J_G(X,f_k)\,d(Y_k,Z)\qquad\text{for }X\in K,\ Z\in r.$$

The proof takes the linear forms $J_G(X,\cdot)$ for $X\in K$ (`exists_dual_J`) and restricts them to the tests invariant under translation by the annihilator $r^\perp$ of $r$. The annihilator is open because $r$ is compact (`IsSelfDualBicharacter.isOpen_annihilator`). Howe finiteness says that these restrictions span a finite-dimensional space. So `exists_generator_expansion` gives $J_G(X,s)=\sum_k J_G(X,f_k)\,J_G(Y_k,s)$ for every $X\in K$ and every $r^\perp$-invariant test $s$. If a test $\varphi$ is supported in $r$, then $\widehat\varphi$ is $r^\perp$-invariant (`bicharacterFourierSB_annihilatorInvariant`). Hence
$$\int\varphi(Z)\,d(X,Z)\,dZ=J_G(X,\widehat\varphi)=\sum_k J_G(X,f_k)\,J_G(Y_k,\widehat\varphi)=\int\varphi(Z)\sum_k J_G(X,f_k)\,d(Y_k,Z)\,dZ.$$
Both $d(X,\cdot)$ and $\sum_k J_G(X,f_k)\,d(Y_k,\cdot)$ vanish off the regular locus and are locally constant at regular points. They are locally integrable by `locallyIntegrable_of_integrable_mul`. So `eqOn_of_integral_eq`, with $U=r$, gives equality on $r$. The self-dual measure is a Haar measure (`isAddHaarMeasure_selfDualMeasure`), hence positive on open sets.

## The main proof

First the topological instances on the Lie algebra are set up from its finite-dimensionality over $F$. These are: topological additive group, Hausdorff, locally compact, second countable, an exhaustion by compact open subgroups, nonarchimedean, and hence totally disconnected. The character $\psi(\langle\cdot,\cdot\rangle)$ is a self-dual bicharacter, and `Kernel.dx` is its Haar measure. `OrbitalsStatement` gives convergence and, for each test $f$, the invariance, local constancy, compact support and boundedness of $X\mapsto J_G(X,f)$. `LieTrace.OrbitalHoweStatement`, applied with the compact set $K$ itself as bound for the orbits, gives Howe finiteness on every compact set $K$.

`OrbitDensityStatement` gives, for each regular $X$, a density $\theta_X$. It is zero off the regular locus and locally constant on it. It is invariant, represents $f\mapsto J_G(X,\widehat f)$, and satisfies the compact log-power bound in $Z$. Let $S$ be the set of points all of whose conjugates are regular. The joint function is
$$d(X,Z)=\theta_{\operatorname{rep}(X)}(Z)\ \text{ if }X\in S,\qquad d(X,Z)=0\ \text{ otherwise}.$$
$S$ is stable under conjugation, and $\operatorname{rep}(X)$ is regular for $X\in S$. The conditions of `DensityStatement` are checked as follows.

- **Vanishing.** If $X$ is not regular, then $X\notin S$ and $d(X,\cdot)=0$. If $Z$ is not regular, then $\theta_{\operatorname{rep}(X)}(Z)=0$.
- **Density.** For $X\in S$, invariance of orbital integrals gives $J_G(X,\cdot)=J_G(\operatorname{rep}(X),\cdot)$, which $\theta_{\operatorname{rep}(X)}$ represents. For $X\notin S$, some conjugate of $X$ is not regular, so $J_G(X,\cdot)=0$ by invariance and `J_of_not_regular`, and $d(X,\cdot)=0$ represents it. This holds for all $X$, so `exists_expansion` applies to $d$.
- **Invariance.** $d(gX,hZ)=d(X,Z)$. The set $S$ and the map $\operatorname{rep}$ are invariant under conjugation in the first variable, and each $\theta_Y$ is invariant in the second.
- **Joint local constancy at regular pairs $(X,Z)$.** Choose a compact neighbourhood $K$ of $X$ and a compact open subgroup $r$ containing $Z$, and expand $d$ on $K\times r$ by `exists_expansion`. Each $J_G(\cdot,f_k)$ is locally constant at the regular point $X$, and each $d(Y_k,\cdot)$ is locally constant at the regular point $Z$. So the finite sum is constant on a product neighbourhood of $(X,Z)$.
- **Bound on compact sets $K\times L$.** Choose a compact open subgroup $r\supseteq L$ and expand $d$ on $K\times r$. Write $\ell(W)=\max(1,-\log|D^G(W)|)\ge1$. On $L$, each $d(Y_k,\cdot)$ satisfies $|D^G(Z)|^{1/2}|d(Y_k,Z)|\le c_k\,\ell(Z)^{m_k}$, either by the bound for $\theta_{\operatorname{rep}(Y_k)}$, or trivially with $c_k=1$, $m_k=0$ when $Y_k\notin S$. By `OrbitalsStatement`, $|J_G(X,f_k)|\le a_k$ for all regular $X$. With $N=\sum_k m_k$ and $c=1+\sum_k a_kc_k$, the triangle inequality and $\ell\ge1$ give, for regular $X\in K$ and regular $Z\in L$,
  $$|D^G(Z)|^{1/2}|d(X,Z)|\le\sum_k a_kc_k\,\ell(Z)^{N}\le c\,\ell(X)^N\ell(Z)^N.$$

No logarithmic factor in $X$ is needed, because the coefficients $J_G(X,f_k)$ are bounded. The statement allows one, and the proof uses $\ell(X)^N\ge1$.

## Source

J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques*, J. reine angew. Math. 465 (1995), VI.3, Lemme, assertions (i) and (iv), and its proof, printed pp. 71–72, for $M=G$; Corollaire IV.7, p. 59, for the expansion.
