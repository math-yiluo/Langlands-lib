# The torus and the full centralizer of the projective involution

`PGL2CentralizerStatement` specializes the distinction in Mœglin–Waldspurger,
vol. 1, I.4.4 (pp. 81–82), and vol. 2, VI.2.3(7) (p. 626) and VII.3.2
(pp. 788–789). Its hypotheses are the field calculation in `PGL2Involution`,
the quotient assertion in `PGL2Quotient`, and a presentation of the ambient
group by an actual adjoint quotient of the general linear group. It asks for
preservation of a geometric Borel pair in both the simultaneous-transfer and
twisted-elliptic conventions, anisotropy of the neutral centralizer, an identification
with the norm-one torus as a maximal torus, its inverse image on field points,
and an isomorphism over the ambient group with the stable centralizer of
`TwistedElliptic`. Both centralizers are defined by the scheme constructions of
`StableCentralizer`. The stable group here is the image of the product of the
neutral group with the central part, which is trivial for the adjoint group.

## Origin of the identification

Put $E=\mathbb Q[i]$ with $i^2=-1$. Its multiplication matrices on the ordered
basis $1,i$ are precisely $aI+bM$. In the inverse image of the full centralizer,
conjugation takes $M$ to $uM$ for a scalar $u$. Squaring gives $u^2=1$, which
splits the inverse image into two open and closed pieces in characteristic zero.
The positive piece is the unit group of $E$, viewed by restriction of scalars.
The reflection $\operatorname{diag}(1,-1)$ translates it onto the negative piece.
After dividing by scalars the positive piece is still connected and is
$$T=(\operatorname{Res}_{E/\mathbb Q}\mathbb G_m)/\mathbb G_m.$$
The isomorphism to `EllipticSL2.schemeTorus (-1 : ℚ)` is induced by
$z\mapsto z/\bar z$. Over the splitting field it sends the class of $(u,v)$ to
$(u/v,v/u)$, hence is an isomorphism by descent. This description avoids the
squaring map that would result from including the norm-one subgroup into the
unit group and then projecting. `Preimage` requires exactly the inverse image
of the neutral inclusion on every field over $\mathbb Q$.

The same splitting diagonalizes $M$ with eigenvalues $i,-i$. The image of the
diagonal torus is maximal and the corresponding triangular Borel is preserved.
The involution is therefore regular, while the second component acts by inversion
on the torus and prevents strong regularity. Galois interchanges the two
eigenlines. The induced action on the rank-one cocharacter lattice is by sign,
so the torus is anisotropic over $\mathbb Q$.
