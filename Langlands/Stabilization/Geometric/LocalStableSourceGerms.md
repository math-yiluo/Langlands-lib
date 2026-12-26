# Principal stable cancellation at a source centre

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 35–38, reduces (3.5) and (3.6) to (3.7), then extends the regular
identity to singular stable distributions. This module treats the
principal datum in the stable source formalism of
`Local.Weighted.GermConsequences`. The integral is `S.integral B` in
the normalization of `Local.Weighted.Stable`, with the system $B$ fixed.
The test $f$ is unstable, so the stable regular sums of its invariant
orbital integrals vanish.

## Expansion and inputs

`PrincipalExpansion` is the stable weighted expansion on the stable
equisingular domain at $D$. Its diagonal term is the integral applied to
the ordinary Shalika projection at $D$. Its strictly intermediate terms
are compositions of the lower germs and the upper integrals in
`StableGermTerm`. Its remaining term is the germ $g$ into distributions
over the ambient centre $U$. The index set is finite. This formulation
uses the expansion with principal intermediate terms. Removing summands
for other endoscopic data from a larger expansion requires their separate
vanishing.

`StableSourceTopTerms` records two sufficient hypotheses for the ambient
term. In the descent case one has a finite sum of lifts of earlier germs,
with arguments tending to their centres in the stable equisingular domain.
Each lift preserves stability on the indicated fibre. In the central
case one has a basis over $U$ in which the nonstable elliptic coordinates
of $g$ vanish near $D$, while $f$ vanishes on the complementary parabolic
vectors. The descent formulas and these elliptic and parabolic hypotheses
are inputs.

## Cancellation and singular extension

`PrincipalExpansion.regular` uses the local induction hypothesis for
integrals and the compatible developments of the earlier triplets.
`prior_stable_germs_of_stability` gives stability and support of the
selected earlier germs. In the descent case this forces stable output
in every summand of the ambient term. In the central case expand in the
basis. Each product has zero coordinate or zero test value, since
instability kills every stable vector. Finiteness supplies one
neighbourhood for the sum.

For a strictly intermediate term, `stable_source_intermediate` first
applies the earlier germ result and then integral stability for a
strictly larger Levi at the original triplet. Compatibility identifies
the two stable structures at the intermediate group. This proves that
the integral output annihilates $f$. No stability hypothesis for the
integral at the original pair is used. `tendsto_sourceStableRow` passes
the expansion and intermediate vanishing to regular stable rows using
the ordinary equisingular convergence of evaluations. Only the diagonal
term remains, as in (3.7).

`PrincipalExpansion.exists_local_epsilon` now applies
`exists_source_stable_interpolant` to obtain a linear map to compact
stable tests at $D$. Its singular values agree with the integral for
every test. The regular identity holds near $D$ for unstable tests
satisfying the ambient alternatives. `PrincipalExpansion.singular`
applies `sourceStableValue_ext` to show that any stable test giving the
same nearby regular values gives exactly the required singular values.
This last step permits local representatives coming from a separate
gluing construction.
