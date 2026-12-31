# Constructing the twisted action on source Jacquet modules

`TraceImage.Separation.sourceJacquetAction` proves `SourceJacquetAction`.
Write $q$ for the quotient by the chart radical $U$, $i$ for the Levi
inclusion, $z$ for the change of origin and $r$ for the positive chart
root.

## Ordinary coinvariants

The proof rewrites $U$ as the rational point image of the algebraic
radical. The normalized Jacquet functor for that represented parabolic,
transported to the Levi's own rational points, gives a finite-length
representation by `leviJacquetFiniteLength`. It is admissible by
`rationalPointsFiniteLengthAdmissible`.

Pulling back `normalizedJacquetOrdinaryEquiv` along `leviPointsEquiv`
identifies this representation with the ordinary coinvariant action
twisted by the inverse half Haar modulus. Finite length passes across
the equivalence by surjectivity of the resulting map of group-algebra
modules. Admissibility passes by `isAdmissible_of_equiv`. Removing the
open-kernel character twist preserves both properties. The action at $m$
now sends $q(v)$ to $q(\pi(i(m))v)$ by the definition of `Jacquet.action`
and the chart's point identity.

## Chart normalization

`StageNormalization.root_mul` gives
$r(mn)r(1)=r(m)r(n)$, so $r(1)/r(m)$ is a character with values in the
complex units. Its kernel is open by local constancy of the chart root.
Twisting the ordinary action by this character gives the required
$\sigma$, still admissible and of finite length.

To verify invariance under the Levi automorphism, conjugate the twisted
point of coordinate $m$ by $m$. This gives the coordinate $\alpha_N(m)$.
The radical automorphisms are conjugate by `exists_adU_intertwiner`, so
`conjugate_scale` and uniqueness of Haar scaling give equality of the
squared roots. Positivity removes the squares.

## The operator at the Levi origin

The map $v\mapsto r(1)^{-1}q(\pi(z)Av)$ is invariant under the radical.
Indeed the twisting character is trivial there, and the chart restriction
identity moves $\alpha_M(u)$ past $z$ as another element of $U$.
`Jacquet.lift` gives the endomorphism $B$ with this formula on classes.

Surjectivity of $q$ reduces the intertwining law to those classes. The
right action identity for the chart gives
$i(\alpha_N(m))z=z\alpha_M(i(m))$. Apply the intertwining law of $A$,
restrict the ambient character to the Levi and use invariance of the
root just proved. Both sides then agree after commuting scalar factors.
