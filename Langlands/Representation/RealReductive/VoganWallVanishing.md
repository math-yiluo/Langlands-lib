# Vanishing on compact directions along a restricted root wall

For a minimal parabolic pair let $\alpha$ be a reduced restricted root.
Suppose its real root space contains no nonzero vector commuting with the
compact centralizer of the split algebra. Then `differential_zero_of_no_fixed`
shows that a compact type satisfying `MeetsGradingBound` at universes zero
annihilates each compact element of the derived Lie algebra commuting with
$\ker\alpha$.

The construction `VoganCompactType.foldDifferential` sends $y$ to
$d\mu(y+\theta y)$, with $\theta$ the Cartan involution. This real linear map
is invariant under $\theta$. By `hasCompactFixedVector_of_fold` it vanishes
on the root space of $\alpha$. It also vanishes on the space for $2\alpha$.
Indeed, `double_root_bracket` writes a vector there as $[E,F]$ with both
vectors of weight $\alpha$. The bracket of their compact projections, each
scaled by two, equals the sum of the folds of $[E,F]$ and $[E,\theta F]$.
The left side acts by zero, and the second fold is compact, derived and of
weight zero, so `differential_zero_of_compactZeroSpace` applies.

Finally `IsGenericWallPoint.decompose` splits the given compact element into
a zero component and vectors of weights $\pm\alpha$ and $\pm2\alpha$.
All nonzero weights lie in the derived algebra, so subtraction shows that
the zero component is derived too. Applying the folded differential gives
zero, and on a compact element this is twice the original differential.
These are internal consequences of the restricted root and grading lemmas.
