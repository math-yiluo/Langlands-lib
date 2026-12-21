# Pullback on one leading double coset

The module specializes the test and measure substitutions of `LeadingPiecesStatement` to one field. This is the calculation of the terms of formula (13) in Waldspurger, *Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*, §6.9. Use the `Aligned` data of a leading centralizer $H$ with inclusion $j$ into $G$. Write $X$ for the total ambient vector and $b$ for the residual vector in the Lie algebra of $H$.

`Aligned.gradePoint` is the element $(Z,0)$ of the centralizer grade at a chosen position $w$ and depth $d$. To show membership, take the central lift given by `Aligned.lift` in the lattice at $w$ and apply the range equality of the full compact model. The underlying pair of coordinates is independent of the field and of the choice of lift.

For a `LeadingMove` with representative $n$ and grade map $\tau$, `positionMass_eq_volume` proves that the denominator in `positionLieIntegral`'s coefficient equals the mass of the full fixer at $w$. The equality of the two sets measured follows pointwise from `LeadingMove.fixer` and the destination model's `full` property.

For an invariant test $\varphi$, `Aligned.inflate_eq` assumes `LeadingTestStatement` and identifies the inflated test on $\operatorname{Ad}((j(a)nk)^{-1})X$, for $k$ in the original compact, with the inflation at $\operatorname{Ad}(a^{-1})b$ of

$$
 y\longmapsto \varphi\bigl(\tau((Z,0)+y)\bigr).
$$

The proof uses the commuting square of subgroup inclusions and the residual vector identity to write $X$ as the image of the sum of the central lift and $b$. It then applies the grade embedding of the move and the invariant-test identity.

`Converges` requires measurability and integrability of the original Arthur integrand. Given this condition, a covering `PositionList`, leading moves with full models at every destination, `LeadingTestStatement` and `PositionLieStatement`, `Aligned.sum_positions` proves the position sum and product integrability at each index. The proof equips rational points with their local field topologies, uses closedness of the subgroup embedding and the Lie stabilizer, and uses right invariance of ambient Haar measure. Nonzero values of the inflated test belong to the lattice by construction, so the list covers the support. The stabilizer comparison, Haar pushforward and discriminant comparison come from `Aligned`. Applying `PositionLieStatement` with the preceding test substitution and rewriting each mass gives the claimed formula.
