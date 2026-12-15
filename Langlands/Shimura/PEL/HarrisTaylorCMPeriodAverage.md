# The rational row after CM averaging

`InitialPolarization.RegularCoordinates` records a basis over the away adeles
and the inverse trivialization of the Tate twist. The basis intertwines the
field action with right multiplication and realizes the rational form $\psi$
on pure tensors with scalar coordinate one. `nonempty_regularCoordinates`
obtains these data by restricting the ring of scalars of a regular frame.
The two equivariance calculations use the actions of $1\otimes r$ and
$b\otimes 1$ respectively, with commutativity of the field for the latter.

For an orthogonal CM trace basis $b_i$ with reciprocal trace weights $w_i$,
`averageForm` is the bilinear form

$$\Psi(x,y)=\sum_i w_i\psi(b_i x,b_i y).$$

`RegularCoordinates.average` computes the Weil pairing for `cmAverage` in
these coordinates. Evaluation of the pairing at two fixed vectors is linear
in the dual-valued homomorphism, and `rationalWeilAlongHom0BilinearMap_pullback`
moves each basis action onto both vectors. Equivariance and the original
pairing identity give the formula term by term. Finally, `scaled_average`
uses functoriality of the rational Tate map under composition to compute the
row $x\mapsto\Psi(1,cx)$ for precomposition by a field element $c$.
