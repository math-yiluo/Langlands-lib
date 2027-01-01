# Changing the identifications in the regularity test

`orderedCoefficients` proves [OrderedCoefficientsStatement](OrderedCoefficients.md).
For the connected induction models, one can test regularity using any
chosen identifications of the two Levi duals. The proof keeps the same
representation families throughout and rescales only the first operator
family.

## Rank and the signed class relation

`rank` pulls the object back along the chart equivalence. Pullback
preserves finite length, so `rationalPointsFiniteLengthAdmissible`
gives admissibility on the rational points.
`admissibleCountableDimension` now bounds the complex rank by $\aleph_0$
on the same vector space.

In `move`, the cuspidal series witness supplies irreducibility of the
pullback of $Y$, hence of $Y$. The rational Aubert functor preserves
irreducibility, and `iso_of_isAubertDual` identifies its value on $Y$
with $B$. To move the relation to $X,A$, transport irreducibility and
the subquotient witness along the pullback of $Y\simeq X$. Keep the
same standard Levi indexed by $I$, cuspidal object and sign $(-1)^{|I|}$.
The two isomorphisms give
equalities of the corresponding finite-length classes, so the original
signed identity proves the new one.

## Change of models

`proportional` compares two isomorphisms $f,k$ with common irreducible
target. By the rank bound, `countableDimensionalSchur` applies to
$f k^{-1}$. Composing with $k$ gives $f=c k$.

In `changeModels`, let $u_0,v_0$ identify the Levi duals in the desired
coordinates and $u,v$ identify them in the given test. Irreducibility
of $\tau$ passes through $f'$ and $v$ to $\tau_w$ and $D_LY$.
Consequently $u_0=c u$ and $v_0^{-1}=d v^{-1}$. To see why the second
comparison uses inverses, write $I,J$ for induction and opposite
induction and $N:DI\simeq JD_L$ for the given comparison. With
$e=b^{-1}I(f)a$, the first map in `Test` is

$$
J(u)N_X D(a)\,D(e^{-1}R)\,D(b)^{-1}N_Y^{-1}J(v^{-1})\mu .
$$

Replacing $u,v$ by $u_0,v_0$ multiplies this map by $cd$ by linearity
of $J$ and bilinearity of composition. The second map
$J((f')^{-1})\mu A$ is unchanged. Thus `scale` multiplies the first
family by $cd$, preserving intertwining near zero and convergence of
each scalar coefficient at zero. `deform` keeps the two action families,
their simultaneous irreducibility at parameters accumulating at zero
and the second operator family. It supplies the source rank bound by
`rank`.

Finally `regular` takes the isomorphisms furnished by `aubertActionIso`
and forgets the rank field of the deformation for the forward
implication. Conversely `move` supplies translated duality and the
irreducibility of $\tau$. Together with `rank` on the Levi, this gives
the extension data of `OrderedConnected.Models`. Applying `changeModels`
with the isomorphisms from `aubertActionIso` gives exactly the required
deformation. Both implications carry the nonvanishing assumptions
unchanged.
