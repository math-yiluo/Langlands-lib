# Matching the domain covers for scheme scalar extension

## Setting

Let $K$ and $L$ be complete nontrivially normed ultrametric fields in universe zero, with a normed $K$-algebra structure on $L$. Let $X$ be a scheme with a structure morphism $f\colon X\to\operatorname{Spec}K$ that is locally of finite type, and let $X_L$ be its scheme base change to $L$, with structure morphism `baseChangedStructure f`. `model K f` is the saturated atlas presentation of the analytification of $X$ glued from its affine opens, and `chartDomain K f U` is the analytic domain of an affine open $U$ in it. `scalarExtendedModel K L f` is the scalar extension of `model K f` to $L$ by the saturated scalar-extension functor.

The intersection statements `scalarExtendedChart_inter` and `baseChangedAnalyticChart_inter` assume in addition that $f$ is separated. All other declarations take no further hypothesis.

## Domains and covers

An affine open $U$ of $X$ gives two analytic domains. `scalarExtendedChart K L f U` is the preimage of `chartDomain K f U` under the scalar projection, a domain of the scalar-extended model. `baseChangedAnalyticChart K L f U` is the chart domain of the preimage $U_L$ of $U$ in $X_L$, a domain of `model L (baseChangedStructure f)`. Both are monotone in $U$. When $f$ is separated, both send the affine intersection of $U$ and $V$ to the intersection of the domains of $U$ and $V$.

`scalarExtendedChart_cover_of_cover` states that the scalar-extended domains of any family of affine opens covering $X$ locally refine the whole space. `scalarExtendedChart_cover` and `baseChangedAnalyticChart_cover` state this for the families of all affine opens. Every member is open, so the proofs reduce to a pointwise cover. For the base change, the preimages $U_L$ of the affine opens of $X$ cover $X_L$.

## Comparison of the two domains

For each affine open $U$, the scalar extension of the localized analytification of $U$ maps isomorphically to both domains. `scalarExtendedChartIso` comes from the chart isomorphism of $U$ and the scalar extension of open domains, `extendedOpenDomainIso`. `baseChangedAnalyticChartIso` is the chart comparison `chartScalarExtensionIso` followed by the chart isomorphism of $U_L$. `scalarExtensionChartDomainIso K L f U` is the composite of the inverse of the first with the second, an isomorphism between the two domains.

`scalarExtensionChartDomainIso_naturality` uses the restriction laws for the two chart-to-domain isomorphisms to show that the comparison commutes with domain inclusions for nested affine opens $U\subseteq V$. The restriction law for `scalarExtendedChartIso` follows by composing with the inclusion of the domain for $V$. For `baseChangedAnalyticChartIso`, the proof combines `chartScalarExtensionIso_restriction` with `affineRestriction_chartIso` to transport the affine restriction square to the domains of the base-changed analytification.

## Sources

These are the two matching covers in the comparison of analytification with ground-field extension, Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §1.4, p. 30 and Proposition 2.6.1, p. 51. The covers use the gluing of affine opens in Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields* (1990), Theorem 3.4.1, pp. 63–64.
