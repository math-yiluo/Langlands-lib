# Coefficient sums of global epsilon values on products

James Arthur, *A stable trace formula III. Proof of the main theorems*, pp. 39–41, uses (3.11)–(3.12′) to replace the place sums of (2.8)–(2.9) with evaluations of epsilon maps. For a basis indexed by $A$, localizations $x\mapsto (x_v)_v$ and coefficients $c(x)$, `coefficientValue` is
$$
  \sum_{x\in A} c(x)g((x_v)_v).
$$
It uses `finsum`. The supporting lemmas require finite support for each distinguished-place contribution and prove finite support of this coefficient expansion after substitution on a product.

`LocalValues` asks for equality of the ordinary values at every place and equality of the distinguished weighted values on the local domain of the epsilon map. The latter hypothesis represents the local identities (3.1), (3.2) and (3.2′) in the respective applications. The two kinds of factor are evaluated at the localization of the same global basis element.

`LocalValues.sum` identifies the inner sum with `epsilonFormula`. At a missing local domain the complementary product must have a zero factor. This kills the original term even though its weighted factor was never compared. `LocalValues.contribution` exchanges the two sums by the separate finite support and invokes the product formula for `epsilonExtension`. `LocalValues.support` bounds the support after substitution by the union of the individual supports.

`LocalValues.epsilon` applies this on products in the specified local domains. For the principal stable term `missing_unstable_factor` uses a place where transfer is zero. If the distinguished factor is outside the intersection of the local domain with the transfer kernel, this unstable place is different from the distinguished one. The assumed kernel inclusion then kills its ordinary factor. `LocalValues.unstableEpsilon` gives the replacement on the resulting product in the global unstable domain.

These results assume the local identities, transfer compatibility and finiteness stated in Lean. Identifying the resulting coefficient sum with a trace distribution requires the corresponding geometric expansion and its simplification on cuspidal tests.
