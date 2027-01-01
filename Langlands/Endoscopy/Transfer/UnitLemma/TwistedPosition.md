# The twisted centralizer at a hyperspecial point

`TwistedPositionStatement` combines the conclusions of J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §5.5 (pp. 63–64) and §5.7(i) (p. 66), in a rational chart for the twisted space.

Let \(K\) be the integral subgroup of the reductive model in `SourceHyperspecial`. The coordinate \(\xi\in K\) represents the integral twisted element \(\eta=\xi\alpha\). Assume the Waldspurger group bound, finite order prime to the residue characteristic in a `TwistedRealization`, and extension of \(\operatorname{Ad}(\eta)\) to a model automorphism. The last hypothesis is the model property used in integral Jordan decomposition.

The connected fixed group exists. For every such \(k:C\to G\), the inclusion is closed, \(C\) is quasi-split connected reductive and inherits the group bound. It admits a reductive model embedded as a closed subgroup of the source model with integral points \(k^{-1}(K)\). Over the maximal unramified extension the model subgroup comes from a split integral pinning with split maximal torus. This gives the unramified and hyperspecial assertions in model language.

Finally \(x^{-1}\eta x\) is integral exactly when \(x=k(d)a\) with \(d\in C(F)\) and \(a\in K\). One can take the same \(a\) to conjugate \(\eta\) to \(x^{-1}\eta x\). Indeed integrality tests \(x^{-1}\operatorname{Ad}(\eta)(x)\) in \(K\), the criterion for the fixed group factorization in `Weighted.IntegralFixedStatement`.
