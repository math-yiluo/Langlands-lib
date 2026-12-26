# Proof of the reduction for the density of one regular orbit

In `OrbitDensityReduction.orbitDensityReduction` we prove [`OrbitDensityReductionStatement`](OrbitDensityReduction.md) by showing that the regular part (`OrbitRegularDensityStatement`), the bound (`OrbitDensityBoundStatement`), the extension across the singular set (`OrbitDensityExtensionStatement`), [`RegularLocusStatement`](Regular.md) and [`DiscriminantIntegrabilityStatement`](DiscriminantIntegrability.md) together imply [`OrbitDensityStatement`](OrbitDensity.md).

## Two measure-theoretic lemmas

Both are stated for a topological space $X$ with a measure $\mu$ and a complex function $\theta$.

- `aestronglyMeasurable_of_eventually_const` shows that if $X$ is second countable and its open sets are measurable, $R$ is open with $\mu$-almost every point in $R$, and $\theta$ is locally constant at every point of $R$, then $\theta$ is almost everywhere strongly measurable. Local constancy makes $\theta$ continuous at each point of $R$, hence continuous on $R$, so $\theta$ is almost everywhere strongly measurable for $\mu$ restricted to $R$. This restriction equals $\mu$ because $R$ has full measure.
- `locallyIntegrable_of_dominated` shows that if $\theta$ is almost everywhere strongly measurable and every point has a measurable neighbourhood $C$ and a real function $w$ integrable on $C$ with $\|\theta\|\le w$ on $C$, then $\theta$ is locally integrable. On each such $C$ the domination gives integrability of $\theta$ on $C$.

## The reduction

Fix $G$, the character, kernel data $P$ with coherent measures, and a regular point $X$. The ambient Lie algebra carries its module topology, which is a Hausdorff, locally compact, second countable topological group. The self-dual measure $dZ$ is an additive Haar measure by the proved `FourierProof.testFourier`. `RegularLocusStatement` says that the regular locus is open and that almost every point is regular for every Haar measure.

1. `OrbitRegularDensityStatement` gives $\theta$. It is zero off the regular locus, locally constant at regular points and invariant, and it represents $f\mapsto J_G(X,\widehat f)$ on tests supported in the regular locus.
2. `OrbitDensityBoundStatement`, applied to this $\theta$, gives for each compact $L$ constants $c>0$ and $n$ with $|D^G(Z)|^{1/2}\,|\theta(Z)|\le c\,\ell(Z)^n$ for regular $Z\in L$, where $\ell(Z)=\max(1,-\log|D^G(Z)|)$. This is the last property required by `OrbitDensityStatement`.
3. $\theta$ is almost everywhere strongly measurable by the first lemma, with $R$ the regular locus.
4. $\theta$ is locally integrable by the second lemma. Around each point take a compact neighbourhood $C$, which is closed and hence measurable, with the constants $c,n$ of step 2 for $C$. Write $d(Z)$ for `lieDiscriminantFactor F Z` and let $w_n=\ell^n$ on the regular locus and $0$ elsewhere. The ambient clause of `DiscriminantIntegrabilityStatement` for this $n$ and the Haar measure $dZ$ gives integrability of $w_n/d$ on $C$. Take $w=c\,(w_n/d)$. At a regular point `Regular G` includes nonvanishing of the quotient determinant, so $d(Z)=|D^G(Z)|^{1/2}>0$ and division in step 2 gives $|\theta|\le w$. At a non-regular point $\theta=0$ and $w_n=0$, so $w=0$ even if $d(Z)=0$, by Lean's convention for division by zero.
5. `OrbitDensityExtensionStatement`, applied to the locally integrable $\theta$, gives $J_G(X,\widehat f)=\int f\theta\,dZ$ for every test $f$.
6. For every test $f$ the product $f\theta$ is integrable. Mathlib's `LocallyIntegrable.integrable_smul_left_of_hasCompactSupport` applies because $f$ is continuous with compact support.

The function $\theta$ with the properties of steps 1, 2, 5 and 6 is the one that `OrbitDensityStatement` asks for.
