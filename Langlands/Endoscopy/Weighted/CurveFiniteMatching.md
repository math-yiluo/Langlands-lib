# Finite matching and degree hits on the curve

Use the curve orbit coordinates of `CurveOrdinaryMatching` over a finite
field, with a smooth separated curve of relative dimension one whose
geometric curve is integral and Noetherian. Take a smooth affine
commutative group with geometrically connected fibres, toric geometric
generic fibre and an unframed Picard representation. Write $\phi$ for
cyclic Frobenius. Fix a degree kernel $N$ containing the principal points
and generating the centralizer together with the Frobenius fixed points.
Let $Z$ be an exceptional set for the cyclic orbit lists.

## Restriction

`Matches` consists of tuples $c$ on $Z$ satisfying
$$
  \sum_{v\in Z} \operatorname{contribution}_v(\operatorname{ind}_v(c_v))
    =\operatorname{obstruction}(j)
$$
in the component classes of the Picard group. `restrictIndex` identifies
these tuples with the matching indices at the twist $\phi(j)^{-1}$.
Indeed the curve comparison `indexEquiv` imposes the corresponding sum
over all places. The exceptional set equivalence `fibre` reduces that sum
to $Z$ and inverts restriction by extending through the identity cells.
The forward map preserves the actual coordinates at each place of $Z$.

## Counting

For a degree cut $D$, let $H(c)$ consist of the degrees accepted on the
unique extension of $c$. The equivalence `restrictDegrees` indexes the
truncation by the pairs $(c,\lambda)$ with $\lambda\in H(c)$. Applying
restriction and then its inverse recovers the original tuple, so the
comparison merely transports the membership proof for a degree. When
all local cell sets and all $H(c)$ are finite, the truncation index is
finite.

If $L_v$ are finite label sets depending on the local cell, `card_hits`
gives the number of labelled hits at this twist as
$$
  \sum_{c\in\mathrm{Matches}} \#H(c)\prod_{v\in Z}\#L_v(c_v).
$$
In `restrictHits`, reassociate the dependent sum by matching tuple first.
For each tuple the label space is independent of the accepted degree,
and the preserved coordinates identify it with the displayed product.
Taking cardinalities proves the formula.
