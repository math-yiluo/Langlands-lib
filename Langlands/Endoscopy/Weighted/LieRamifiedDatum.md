# Ramification and the endoscopic reflection subgroup

Let $D$ be the ambient based root datum and $\kappa$ a point of its complex
dual torus. The roots of `kappaRootDatum D κ` are indexed by the roots
$\alpha$ of $D$ with $\kappa(\alpha^\vee)=1$. Fix a base $b$ of this
subsystem. Suppose that a group $\Gamma$ acts by a homomorphism
$w\colon\Gamma\to W(D)$ fixing $\kappa$. The application is to the action
on a matching torus of inertia for an unramified ambient datum.

`lieInertiaStabilizer` sends $\sigma$ to $(w(\sigma),1)$ in the extended
stabilizer. `lieBasedAction` projects this element by `kappaWeylProjection`
and applies `kappaOH`. This corrects the action by the Weyl group of the
subsystem to preserve $b$. It acts on the entire root datum, including
central directions.

`lieBasedAction_eq_one_iff` identifies the kernel with the inverse image
under $w$ of `dualRootWeyl D κ`. For one direction, `kappaWeyl_range` and
`kappaWeylProjection_ker` show that a product of the subsystem reflections
projects to the identity. Conversely, use `kappaProduct_bijective` to write
the stabilizer element as a subsystem Weyl element times a base preserving
factor. If the latter acts trivially on the endoscopic datum, its action on
the ambient character lattice is trivial by `kappaOH_weight`. The character
lattice determines a root datum automorphism. Applying `extendedAut` therefore
identifies $w(\sigma)$ with the image of the subsystem Weyl element.
`lieBasedAction_ne_one_iff` deduces that a nonidentity based action detects
some $\sigma$ outside the reflection subgroup, as required in
`exists_lieWeylDifference`.

## Passage to the connected centre enlargement

`lieAuxiliary_ext` uses the identification of the auxiliary characters
$(q,x)$ with the pairs $(q+x,x)$ in `ConnectedCentreDatum.pullbackEquiv`.
Two endomorphisms on the auxiliary cocharacters coincide if they agree on
both the embedded original cocharacters and the cocharacters dual to second
projection. Indeed, by double duality each character precomposed with either
endomorphism is again a character. Agreement on the two subgroups gives
equality of both coordinates of this character in the pullback.

By `embed_weyl` and `snd_weyl`, the lifted Weyl action agrees with the
original action on the first torus and fixes the second torus pointwise.
Thus `lieAuxiliary_weyl` identifies the enlarged action from these two
restrictions. It uses the contravariant coweight map, so the action compared
with $w(\sigma)$ on cocharacters is the action of $\sigma^{-1}$.

These are lattice consequences of the extended Weyl stabilizer decomposition
and the connected centre construction. Identifying the based action with
that of a given endoscopic group requires a matching torus identification.
