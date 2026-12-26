# Fixed centres for an induced central torus

James Arthur, *A stable trace formula II. Global descent formulas*, §2,
pp. 20–21, proves (2.2) using the two exact rows of dual centres and
the local and global consequences of those rows. `PermutationCentre`
describes one row on character modules. For the ambient row the modules
are the characters of $\widehat C$, $Z(\widehat{\widetilde G})$ and
$Z(\widehat G)$, respectively. The second row has the same first term
and uses the endoscopic groups. A finite permuted basis represents the
induced torus condition. The two intertwining maps are required to give
a short exact sequence of integral modules. This module works from
such a sequence and does not construct it from a reductive group.

## Fixed points

The proof uses the full fixed centres to deal directly with the index
in `Coefficient.barredCentreOrder`. For a group $\Gamma$ and a row
$0\to K\xrightarrow{i} X\xrightarrow{p} M\to0$ it gives exactness of

$$
1\longrightarrow \operatorname{Hom}(M,\mathbb C^\times)^\Gamma
\xrightarrow{p^*}\operatorname{Hom}(X,\mathbb C^\times)^\Gamma
\xrightarrow{i^*}\operatorname{Hom}(K,\mathbb C^\times)^\Gamma
\longrightarrow 1 .
$$

`injective` uses surjectivity of $p$. In `exact_iff`, a character trivial
on $i(K)$ factors through $p$ as a homomorphism into the additive model
of the complex units. Surjectivity of $p$ and equivariance make its
factor invariant. Conversely a pullback is trivial on the kernel.

For `surjective`, $\Gamma$ is a compact topological group and the
action on $X$ has open kernel. Its range is finite. The coinvariants
of the permutation module $K$ are torsion-free, so the norm argument of
`Langlands.Algebra.CoinvariantsNormTorsion` makes $K_\Gamma\to X_\Gamma$
injective. A fixed character factors through $K_\Gamma$. Divisibility
of $\mathbb C^\times$ extends this character to $X_\Gamma$, giving
the desired invariant lift.

## Localization

For the absolute Galois group of a number field and open action kernels
on $X$ and $M$, `kernelOrder` applies the isomorphism `centreLocalization`
from `Langlands.Stabilization.Descent.CentreLocalizationProof`. The
linear equivalence `kerEquiv` transports the permuted basis to
$\ker p$. The orders compared are those of `Coefficient.kerOne`, the
kernels of localization in degree one for the complex dual modules.
Taking cardinalities of the isomorphism requires no choice of measures.
