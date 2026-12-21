# Admissible places for the quarter turn

The generalized Weyl discriminant and both notions of admissibility
are those of [Admissibility](../../Admissibility.md), from J. Arthur,
*A stable trace formula I. General expansions*, §1, pp. 15–17. The
point $c$ of [Jordan](Jordan.md) is the semisimple part used for the
coefficient test on the product of a quarter turn and a transvection.

## Arithmetic

Over a number field $F$, put $P=X^4(X+2)^2$ (`rotationPolynomial`).
The factor $(X+2)^2$ has constant coefficient $4\ne 0$. Shifting its
coefficients by four places gives `rotationPolynomial_trailing`,
so $P$ is nonzero. Mapping the same expression over the ring of integers
to $F$ proves integrality of every coefficient at every finite place.

`essentialPlaces` is the union of all archimedean places and the primes
containing $2$. The latter set is finite by ideal factorization of $(2)$.
For a finite place $v$, the valuation of $4$ is one exactly when $2^2$
does not belong to the prime of $v$, equivalently when $2$ does not
belong to it. Thus `essentialPlaces_subset_iff` identifies containment
of this finite set in $S$ with the archimedean condition and the unit
condition for $4$ outside $S$.

The singleton criteria from `Admissibility` now prove
`rotationPolynomial_admissible_iff` and
`rotationPolynomial_adelicAdmissible_iff`. The singleton of localizations
on $S$ and the singleton of diagonal adelic coefficients each pass their
respective test exactly when `essentialPlaces` is contained in $S$.
One may therefore include any further finite set of places in $S$.
The group and central data can impose additional conditions on $S$.

## Discriminant statement

For any connected reductivity witness for
$G=\mathrm{SL}_2\times\mathrm{SL}_2$ over $\mathbb Q$,
`DiscriminantStatement` asserts
\[
\det((1+X)I-\operatorname{Ad}(c))=P,\qquad D^G(c)=4
\]
and the two equivalences above for this actual shifted characteristic
polynomial. The proposed factorization comes from conjugation on the
first trace-zero matrix. In coordinates
$\left(\begin{smallmatrix}a&b\\d&-a\end{smallmatrix}\right)$ the action
is $(a,b,d)\mapsto(-a,-d,-b)$. It has two negative directions and one
fixed direction. The second factor contributes three more fixed directions.
