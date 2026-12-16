# The finite local invariant and the fundamental class

`Langlands.GaloisCohomology.Local.finiteInvariantStatement` proves
[`FiniteInvariantStatement`](FiniteInvariant.md). Let \(F\) be a nonarchimedean
local field, \(E/F\) finite Galois of degree \(n\), and \(K\) a separable
closure of \(F\) with the given embedding of \(E\) over \(F\). The proof uses
the Brauer comparison for this embedding. It works in either characteristic
and requires no choice of local field structure on \(E\) from the caller.

## Computing the invariant and its kernel

By `BrauerComparison.exists_relativeClass_eq`, every relative class \(a\)
comes from a central simple \(F\)-algebra \(A\) with a splitting chart
\(e : E\otimes_F A \simeq M_I(E)\). In `finiteInvariant_relativeClass`,
`brauerContinuousEquiv_at_chart` identifies the inflation of `relativeClass e`
with the continuous Brauer class of \(A\). Applying the inverse cohomology
comparison gives `brauerEquiv F K (Brauer.classOf A)`. Thus
`invariant_brauerEquiv` gives
\[
  \operatorname{finiteInvariant}_{F,E,K}(a)=\operatorname{inv}_F([A]).
\]

If this is zero, `localBrauerInvariant_eq_zero_iff` gives a matrix
presentation of \(A\) over \(F\). Its scalar extension to \(E\) has zero
relative class by `relativeClass_eq_zero_of_split`. The two charts can
have different index types, so `finiteInvariant_injective` uses
`relativeClass_eq_of_indices` to conclude that \(a=0\). This proves
injectivity since the invariant is additive.

## Image and normalization

`degree_smul_invariant_eq_zero_iff` equips \(E\) locally with the spectral
norm, valuation and local field structure of `LocalField.FiniteExtension`.
For these choices the embedding of \(F\) is continuous and respects the
valuation. Hence `localBrauerInvariant_scalarExtension` gives
\[
  n\operatorname{inv}_F([A]) = \operatorname{inv}_E([E\otimes_F A]).
\]
The right side vanishes exactly when \(E\otimes_F A\) splits.

For the forward implication in `mem_range_finiteInvariant_iff`, the chart
realizing a relative class already exhibits this splitting after reindexing
its matrices from \(\operatorname{Gal}(E/F)\) to a finite ordinal. Conversely,
for \(q\in\mathbb Q/\mathbb Z\) with \(nq=0\), surjectivity of the Brauer
invariant gives a Brauer class of invariant \(q\). Quotient induction
reduces to a representative \(A\). The criterion gives a splitting chart
over \(E\), whose relative class has invariant \(q\) by the computation above.

Since \(n>0\), multiplying \(1/n\) by \(n\) gives the integer \(1\), which
maps to zero under `rationalClass`. `existsUnique_finiteFundamentalClass`
therefore obtains a preimage of \(1/n\bmod\mathbb Z\) from the image
formula and uses injectivity for uniqueness.

## Restriction

Let \(L\) be a compatible intermediate local field as in the statement,
with \(K\) also a separable closure of \(L\). For a chart \(e\) of \(A\)
over \(E\), `relativeClass_baseChangeSplittingChart` computes the relative
class of the induced chart of \(L\otimes_F A\) over \(E\) by inflation
from \(E\) to itself followed by restriction to \(\operatorname{Gal}(E/L)\).
By `relativeClass_enlargedSplittingChart`, this inflation computes the
class of another chart over \(E\), which agrees with the original class
by `relativeClass_eq`. Thus the induced chart represents the required
restriction. `finiteInvariant_relativeRestriction` applies the chart
computation over both bases and `localBrauerInvariant_scalarExtension`
for the given continuous valuative extension \(L/F\). The multiplier is
\([L:F]\), even when \(L/F\) is not Galois.
