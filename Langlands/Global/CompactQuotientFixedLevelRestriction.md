# Restriction to a compact quotient at fixed level

Let \(j:N\to H\) be a continuous homomorphism of topological groups carrying the subgroup \(\Delta\) into \(\Gamma\). The induced map `subgroupQuotientMap` takes \(\Delta n\) to \(\Gamma j(n)\), is continuous and intertwines right translation by \(N\).

For the integral estimate, assume \(H\) is Hausdorff and locally compact, \(\Gamma\) is closed, and \(\Gamma\) carries a regular two-sided Haar measure. Use Borel structures on \(H\), \(\Gamma\), and the compact quotients \(\Delta\backslash N\) and \(\Gamma\backslash H\). The inner and outer quotients carry right-invariant probability measures \(\mu\) and \(\nu\), respectively. The outer measure is regular and positive on nonempty open sets. For each \(\gamma\in\Gamma\), assume there is a \(\mu\)-preserving homeomorphism \(e_\gamma\) of the inner quotient such that `subgroupQuotientMap` at \(e_\gamma(\Delta n)\) equals \(\Gamma j(n)\gamma\) for every \(n\in N\). This compatibility makes the fiber average independent of the outer representative.

Let \(O\) be an open subgroup of \(H\) whose elements admit factorizations \(\gamma j(n) s k\), with \(s\in S\) and \(k\in K\). Suppose \(f\) is continuous on the outer quotient, right \(K\)-invariant, and its norm is right \(S\)-invariant. The average of \(|f|^2\) over an inner fiber is constant on the image of \(O\). Right invariance removes \(k\) and \(s\), and right invariance of \(\mu\) removes \(n\). The common average is the square integral of the restriction. It is nonnegative on every fiber. Integrating gives

\[
\nu(\{\Gamma o:o\in O\})\int_{\Delta\backslash N}|f(\Gamma j(n))|^2\,d\mu
\;\leq\; \int_{\Gamma\backslash H}|f|^2\,d\nu.
\]

The image of \(O\) is open and contains the identity coset, so its mass is positive when \(\nu\) is positive on nonempty open sets. The proof uses `integral_compactSubgroupAverage_real` for the integral of the fiber averages. This derived estimate gives a fixed-level restriction bound motivated by the compact quotients in Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, §5.2, proof of Lemma 5.6, printed pp. 137–138.
