# Central character in transfer factor descent

This module isolates the product argument at the end of James Arthur,
*A stable trace formula II. Global descent formulas*, §4, Lemma 4.2,
pp. 56–57, after (4.7).

`CentralMultiplier` records a central rational point in a global group, a
lift to a maximal torus over the same field, and local values given on that
lift by `IsDeltaTwoFamily` for the torus. Thus the comparison with a family
of local Weil pairings from a global class is an input. `product` applies
`torusProduct` with global Tate–Nakayama duality and torus localization. The
values have finite multiplicative support and their product is one.
`product_on` restricts this identity to any finite set containing the support
and takes the underlying complex values.

For the **specified** set of places, `UnramifiedValue` permits a different
choice of closed local subgroup at each outside place. It requires a
character on that subgroup trivial on compact subgroups, with the given
value on the localization of the point. This captures the property used
when computing the central character in a convenient local torus. Given
`BoundedOutside`, pull a compact subgroup containing the point back along
the closed embedding. The resulting subgroup is compact and contains the
lift, proving `UnramifiedValue.eq_one`. This proves `cancel` without
changing the set of places. `eventually_cancel` is a separate consequence
of finite support for a **fixed** family of values. Neither lemma constructs
the comparison with transfer factors or the unramified local characters.
