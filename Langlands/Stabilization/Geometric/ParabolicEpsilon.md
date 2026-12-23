# Coefficient expansions on the two global test spaces

Arthur, *A stable trace formula III. Proof of the main theorems*, pp. 24, 39–41, combines (2.8) and (2.9) with (3.11), (3.12) and (3.12′) in the proof of Corollary 3.3. Here these implications are proved for coefficient expansions. Identifying such a sum with a trace distribution is a further step.

## Domains and local data

`EpsilonData` includes a set of contributing places, local domains, local argument spaces, the localization of the global basis and the two kinds of local maps. `transform` uses `ProductEvaluation.epsilonExtension`. Its restriction to the designated test space is the epsilon map. On arbitrary inputs outside this space it can depend on the linear extensions. `Allowed` ensures that for products in use, each summand where the distinguished argument lies outside its domain has a zero ordinary factor elsewhere. Hence evaluation on these products is independent of the extensions.

In the stable case `stableDomain` imposes the transfer kernel in addition to the local zero space precisely for the **global** principal datum. For this datum we require that every ordinary factor map kill that kernel. `allowed_stable` then uses the unstable factor of the product. If the distinguished argument misses its domain, the unstable factor is at a different place. For a supplementary datum the local zero space suffices, even when its localization is principal somewhere.

## Passage from products to the intersections

Assume the parabolic sums have pointwise finite support as in `ParabolicTerms.FiniteAt`. The input `hs` gives, for each generating product, place factors satisfying the corresponding single-place expansion and `Matches`. The latter requires the local comparisons on their domains and separate finite support at each place. The forms of the expansions are those of `sub_par_reduction` and `stablePar_reduction` in `CuspidalReduction`, allowing a separate place restriction for each stable datum.

`Matches.value` and `Matches.finite` use `EpsilonContribution` to replace each contribution by a coefficient sum on the transform and to bound its support. `ParabolicLinearity.productForm` thus gives a linear form on the span without requiring uniform support bounds. The parabolic side is linear by the same module. The spanning equalities of `TwoPlaceEpsilon` and `ProductEvaluation.ext_products` give the conclusions for all tests in the intersections.

* `sub_par_epsilon` gives $I^{\mathcal E}_{\rm par}-I_{\rm par}$ on the intersection of the zero and two-place spaces as $|W(M)|^{-1}$ times the $a^M$ expansion.
* `stablePar_epsilon` gives $S^G_{\rm par}$ after also intersecting with the kernel of the tensor transfer. The expansion retains the $\iota(M,M')$ weights and the individual $b^{\widetilde M'}$ sums with the same Weyl factor.

The input `ProductEvaluation` uses faithful local function realizations. In the stable case the global transfer must act on products as the tensor of the local transfers. The statements are algebraic implications and do not supply the analytic local comparisons or the product expansions.
