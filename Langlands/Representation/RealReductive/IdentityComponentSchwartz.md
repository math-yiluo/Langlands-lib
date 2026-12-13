# Restriction of cusp forms to the identity component

Let $G$ have inner type and satisfy ${}^0G=G$. The theorem
`IsFullGroupCuspForm.identityComponent` restricts a cusp form to
$H=G^\circ$. This is an auxiliary reduction for the vanishing argument
in Wallach, *Real Reductive Groups I* (1988), §7.6.6, printed p. 257.

First, the central split Lie subspace of $H$ maps into that of $G$.
Every element of the latter exponentiates into ${}^0G$, so it vanishes by
the split component product theorem for inner type groups. Connectedness
then gives ${}^0H=H$.

For the Schwartz estimates it suffices to assume ${}^0G=G$.
`identityComponentZeroInclusion` includes ${}^0H$ in ${}^0G$, and
`identityComponentZeroLieInclusion` is the linear inclusion obtained
by testing the one-parameter subgroups in the common ambient algebra.
The two exponential maps commute with these inclusions, as is seen by
applying the faithful representation. Smoothness therefore pulls back
by composition with a continuous linear map in exponential coordinates.
Induction on each derivative word shows that the mixed derivative is
the restriction of the ambient derivative with the included directions.
The spherical function and Cartan length agree on $H$, so each weighted
supremum is bounded by the corresponding ambient seminorm. This proves
`schwartzSpace.identityComponent` for any Iwasawa coordinates on $H$.

Finally choose such coordinates and use
`IsFullGroupCuspForm.identityComponent_constantTerm` to transfer the
integrability and vanishing conditions on translated nilradicals.
