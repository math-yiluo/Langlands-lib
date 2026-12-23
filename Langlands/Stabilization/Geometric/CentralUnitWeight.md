# Central sections and the descent weight

In J. Arthur, *A stable trace formula I. General expansions*, §2, pp. 27–28,
(2.4) writes the ordinary coefficient of a rational class with semisimple
part $x$ as the unipotent coefficient on the neutral centralizer, multiplied
by the ellipticity and outside-level indicator and divided by a stabilizer
order. The stabilizer here is taken in the group of rational components of
the centralizer. The central translations in (2.6) give a separate factor.

`CentralUnitWeightStatement` gives the central case of the factors in (2.4).
Let $i:Z\to G$ be a central homomorphism from a commutative group scheme
over a number field to a connected reductive group, and let $x=i(z)$ for a
rational point $z$. The identity of $G$ represents the full centralizer
and the neutral centralizer inclusion is an isomorphism. The point is
elliptic in the cocharacter sense of `Descent.IsElliptic`. Both rational
and stable component groups have order one, as does every subgroup of
the rational component group.

For any finite set $S$ and levels $K$, the indicator `invariantWeight` is
one exactly when $z$ belongs to `centralUnits S i K`, and is zero otherwise.
Indeed every conjugation fixes the local image of $x$. No maximality
hypothesis on the levels enters this calculation. For a central unit these
facts remove the numerical factors of (2.4). Identifying the unipotent
coefficients for isomorphic centralizers involves their measure conventions
and is outside this statement.
