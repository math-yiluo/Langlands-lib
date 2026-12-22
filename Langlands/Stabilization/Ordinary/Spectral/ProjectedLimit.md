# Selection by powers inside a centrally projected trace

This is a version of the selection step of Arthur, *A stable trace formula III*, §4, pp. 44–46, for a single weighted family of traces. In the application the selected set is a fibre of the infinitesimal character. The argument works for any subset of classes admitting the given peak.

## Restriction of estimates

`TraceFamily.estimated_subset` shows that the translate estimates for a set $s$ of unitary classes hold on each subset. The closed span of the selected isotypic parts decreases under restriction. For each approximating function the space defined by the translation relations therefore embeds in the old one. The rank bound follows by inclusion, with the same approximations and the same error estimate.

## Projected traces

Let $B$ be a finite family of weighted traces with spectrum selected by $s$ and projected to a character of a central subgroup by averaging over a probability quotient. Assume the rational subgroup used for averaging acts trivially, the character is continuous and trivial there, and right translations preserve this probability measure. Suppose $f$ and $g_n$ have the required translate estimates. For each class in `centralSupport` suppose
$$\pi(g_n)=\beta(\pi)^n\pi(f)$$
where $\pi(f)$ denotes the character value. Where this value is nonzero, assume $\beta=1$ on $r$ and $|\beta|<1$ elsewhere.

`TraceFamily.projected_limit` proves that the projected traces on $g_n$ converge to the projected trace on $f$ with spectrum restricted to $s\cap r$. Expand the traces over `centralSupport`. The absolute values of the original summands form a summable majorant by the projected expansion of $f$. The powers converge termwise to the indicator of the selected classes after multiplication by each original summand. Dominated convergence for series and a reindexing of the restricted central support give the result. The translate estimates for the last expansion follow by the subset lemma.

## Archimedean operators

`CentralDatum.powerLift` lifts the $n$-th power of `projectedAction` back to norm-one tests. For a connected reductive group, `CentralDatum.projected_power_limit` takes these representatives as $g_n$. The central character is restricted to the height kernel. In addition to the projection and estimate assumptions, the theorem uses a quotient measure compatible with the central kernel integration, an archimedean operator preserving the test bounds and its common local scalar law on the contributing irreducibles. The character identities then follow from `character_projectedAction_pow`, since the input estimate supplies traceability. This argument treats one trace family. It makes no uniform summability assertion over different trace families.
