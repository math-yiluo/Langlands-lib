# The pairing contribution at a rational reference pair

This module implements the cancellation in the proof of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), Proposition 4.4.1, for the diagram of tori in `CoverTori`. For the chosen maximal torus $S$, write $T=S_{\rm sc}$ and $U=S$. Their finite subgroups are $Z_{\rm sc}$ and $Z_{\rm der}$ respectively.

`scRestriction` restricts a dual plus element for the simply connected group to the completed pair for $T$. `projectedClass` first localizes a global rigid class on $T$ and then pushes it to $U$ using the map on centers. The commuting squares over the completion follow by base change from `scTori`, `torus_square` and `quotientTorusMap_comp`.

For a global plus character $r$ of the covering torus, a local central correction character $y_v$ and a local character $t_v$ on $U$, `PullbackIdentity` says that $t_v$ pulls back to $r_v\,y_v|_T$ on the quotient cocharacters. The equivalence `pullbackIdentity_iff` lets one check this on the global geometric lattice by the chosen embedding at $v$, since the map on cocharacters commutes with completion.

Let $x$ on $T$ lift the conjugate of the global cocycle $z$ on the simply connected group. Under the character identity, `reference_pairing` proves
$$
\langle z_v,y_v\rangle\,\langle f_*x_v,t_v\rangle^{-1}
=\langle x_v,r_v\rangle^{-1}.
$$
Indeed, `IsConjugateLift.map_localization` identifies the class of $z_v$ with the image of the localized class $x_v$. Applying `corrected_pairing` with the normalized local dualities cancels the central term. For a global torus family compatible with localization, `reference_pairing_product` now applies the diagonal pairing formula to $x$ and $r$. It gives finite support and product one for the left side. The lift, the character identity, and the identification of $f_*x_v$ with the invariant of a pair of elements are separate geometric questions.
