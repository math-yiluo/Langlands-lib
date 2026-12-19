# The spectral unit group and specialization

Let $D$ be a line bundle on $Y$. Write $C_D$ for the coefficient bundle for
monic polynomials of degree $n+1$ and $I_D\to C_D$ for `incidenceMap D n`,
which remembers a root on the source. For $Y=X$ over a base $B$ and a
family of parameters $a:S\times_B X\to C_D$, write $\pi_a$ for `π X a`,
the pullback of the incidence map.

`forgetRoot_lfp`, `incidenceMap_lfp` and `π_lfp` prove local finite
presentation. The affine algebra obtained by adjoining a root is finitely
presented by the one equation. Pullback using `forgetRoot_presentation`
gives the property in coordinates. `Dilation.Equivariant.map_property`
transports it across local frames of the line bundle, and one more
pullback gives the assertion on the spectral curve.

Together with finiteness and flatness in `SpectralRank`, these are exactly
the hypotheses needed to apply `UnitRestrictionStatement`. Assuming that
statement, `exists_units` gives a smooth affine commutative group $J$ over
$C_D$ representing units on $I_D$. Given any such representation,
`units` applies `UnitRestriction.baseChange` to `Spectral.isPullback`.
Thus the group `centralizer X J a` represents units on the spectral curve
for every $a$. `exists_family_units` collects the conditional existence
and the simultaneous conclusions, using stability of smoothness and
affineness under base change.

This specializes the auxiliary unit functor to the spectral construction of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.4.1 (p. 59) and
§5.1 (p. 90). The motivation is the group of automorphisms of the trivial
line in the Picard groupoid of the spectral curve. Here `centralizer` is
the pullback construction of `Hitchin.Picard`. The comparison with the
regular centralizer of a matrix is separate. No reducedness condition on
the spectral curve enters this calculation.
