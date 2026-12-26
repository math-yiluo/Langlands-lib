# Null sets of Haar measures on finite-dimensional spaces over a local field

The module `Langlands.Endoscopy.LieKernel.RegularNull` collects the measure-theoretic
facts used for the regular locus of the Lie algebra: polynomial zero sets and proper
subspaces are null for every additive Haar measure, and subspaces with the subspace
topology have continuous linear coordinates.

Throughout, $F$ is a nonarchimedean local field (`IsNonarchimedeanLocalField F`) and
$V$ is an $F$-vector space with a topological additive group structure and its Borel
σ-algebra.

## Statements

* `nhdsNE_neBot F x`: no point $x$ of $F$ is isolated, i.e. the punctured
  neighbourhood filter `nhdsWithin x {x}ᶜ` is nontrivial.
* `ae_eval_ne_zero e μ p hp`: let $e\colon V\to F^m$ be a continuous linear
  isomorphism, $\mu$ an additive Haar measure on $V$ and $p\in F[X_1,\dots,X_m]$
  a nonzero polynomial. Then $p(e(x))\neq0$ for $\mu$-almost every $x$.
* `measure_submodule_eq_zero e μ W hW`: with $e$ and $\mu$ as above, a subspace
  $W\neq V$ has $\mu(W)=0$.
* `nonempty_coordinates W`: let $R$ be a topological field and $M$ a
  finite-dimensional $R$-vector space with its module topology. Every subspace
  $W\subseteq M$, with the subspace topology, is isomorphic as a topological
  vector space to $R^{\dim W}$.

## Proofs

`nhdsNE_neBot`. If $x$ were isolated, $\{x\}$ and hence its translate $\{0\}$ would
be open. The neighbourhoods of $0$ have the basis of valuation balls
$\{y : v(y)<r\}$ with $r>0$ (`IsValuativeTopology.hasBasis_nhds_zero'`). Pick
$\gamma$ with $0<\gamma<1$ in the value group (the valuation is nontrivial) and $y$
with $v(y)=r\gamma$ (surjectivity of the valuation). Then $v(y)<r$, so $y=0$, and
$r\gamma=v(0)=0$ contradicts $r\gamma>0$.

`ae_eval_ne_zero`. Transport the product of Haar measures on $F$ to a Haar measure
$\nu$ on $V$ along $e^{-1}$. The Library's
`Langlands.Analysis.ae_eval_ne_zero` (module `Langlands.Analysis.Local.PolynomialZeroSet`)
states that a nonzero polynomial is nonzero almost everywhere for the product Haar
measure on $F^m$; it needs $F$ Hausdorff and second countable
(`LocalFieldTopology.t2Space`, `LocalFieldTopology.secondCountableTopology`) and the
nontriviality of punctured neighbourhoods from `nhdsNE_neBot`. Pulling back along
the homeomorphism $e$ (the set $\{p\circ e\neq0\}$ is open, hence measurable) gives
the statement for $\nu$. Any two additive Haar measures on $V$ are mutually
absolutely continuous (`Measure.absolutelyContinuous_isAddHaarMeasure`), so it
holds for $\mu$.

`measure_submodule_eq_zero`. A proper subspace $W$ lies in the kernel of a nonzero
linear form $\ell$ (`Submodule.exists_le_ker_of_lt_top`). In the coordinates $e$,
$\ell$ is the evaluation of the linear polynomial
$p=\sum_j\ell(e^{-1}(\delta_j))X_j$, and $p\neq0$ because $\ell\neq0$. So
$W\subseteq\{p\circ e=0\}$, which is null by `ae_eval_ne_zero`.

`nonempty_coordinates`. Take the linear isomorphism $b\colon W\to R^{\dim W}$ given by
a basis (`Module.finBasis`). It is continuous because it is the restriction to $W$ of
the linear map $b\circ\pi\colon M\to R^{\dim W}$, where $\pi$ is the projection onto $W$
along a complement (`Submodule.projectionOnto`). Linear maps out of a space with the
module topology are continuous (`IsModuleTopology.continuous_of_linearMap`). Its
inverse is continuous because its composite with the inclusion $W\to M$ is a linear
map out of $R^{\dim W}$.
