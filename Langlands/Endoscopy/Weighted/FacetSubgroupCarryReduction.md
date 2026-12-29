# Restoring the character heights after an apartment move

`facetSubgroupCarryReduction` proves `FacetSubgroupCarryReductionStatement`.
It assumes `FacetSubgroupApartmentStatement` and obtains the two clauses of
`Chart.CarriesTo` required by `FacetSubgroupCarryStatement`.

Apply the apartment hypothesis with the given data and geometric move.
Write $w'$ and $m$ for its position and rational subgroup element, and set
$n'=i(m)n$. The bounds already hold for $w'$ and $n'$.

For each rational character $\chi$, `PositionDescent.character_fixed`
shows that $\chi(g)$ is fixed by the subgroup fixing the tame field.
By the fixed field identity it belongs to the tame field, and as a unit
it is nonzero. `PositionDescent.val_tame` therefore gives a rational number
$Q(\chi)$ whose image in $\mathbb R\cup\{\infty\}$ is its valuation.
Evaluation of a sum of characters multiplies their values
(`rationalCharacters.comp_add`), so additivity of the valuation and
injectivity of the casts make $Q$ additive.

Write $J$ for the negative integer valuation of the character values at
$n'$, cast to $\mathbb Q$. Its real image is `valuationHeight` with the
sign used in `Chart.CarriesTo`. With $\lambda$ denoting `LeviHeight.restrict`
in $C$, the missing displacement is the additive map
$$
H(\chi) = Q(\chi) + J(\chi) - (w'-v)(\lambda(\chi)).
$$
Apply `restrictedHeightStatement` to $C$ and its identity restriction
`Chart.Restricts.refl C`, using the given realization of $t$. This yields a
rational direction $c$ vanishing on every root in $R$ and satisfying
$c(\lambda(\chi))=H(\chi)$. The additional invariance of $c$ is unused.

Take $w=w'+c$ and keep $m$. After combining the casts in the height
equation, substitution gives
$(w-v)(\lambda(\chi))=Q(\chi)+J(\chi)$ by rational arithmetic.
In the changed chart `SubsystemMotion.splitBound_add_iff` removes $c$
because its root values are zero. Composing with the bounds from the
apartment hypothesis gives the desired equivalence at every depth.
