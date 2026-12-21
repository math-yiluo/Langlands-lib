# Pinned products on the split and unitary standard Levis

`Langlands.Endoscopy.ClassicalTits.application` proves
[ApplicationStatement](TitsApplication.md). Both parts apply the same
[Frame.path](TitsPathProof.md) to the standard parabolics attached to the
cuts $c,d,e$ in that order.

## The geometric inputs

For the source flag $c$ the geometry theorem supplies `Realizes`. Thus
matrix coordinates are faithful, the source level is standard and every
integral cocharacter of the split center has a rational realization. At
$d$ and $e$ we extract standardness from the corresponding realizations.
The geometry theorem also supplies `Transport` for the pairs $(c,d)$,
$(d,e)$ and $(c,e)$. The classification theorem for each pair gives
`WeylRange`, in particular a rational representative with the prescribed
matrix that transports the upper triangular and diagonal pair of the
connected Levi.

* In split types B and C these are [BC.geometry](TitsSplitBCGeometryProof.md)
  and [BC.classification](TitsBCClassificationProof.md). The splitting
  field is $F$. The signed action uses $n$ axes for both the odd special
  orthogonal group and the symplectic group.
* For the two unitary parities these are [Unitary.geometry](TitsUnitaryProof.md)
  and [Unitary.classification](TitsUnitaryClassificationProof.md), proving the
  [unitary transporter classification](TitsUnitaryBased.md). We use the
  whole absolute type A diagonal torus over $E$, of rank $2n$ or $2n+1$.
  The levels carry the negative reversal action. The representatives are
  rational points over $F$ even though their matrices are read over $E$.

## Applying the product formula

For actions $a,b$ in order, faithfulness identifies the respective
transporters from geometry and classification for $a,b,ba$. Thus the
representatives $g,f,j$ have the prescribed matrices given by every
reduced expression of the connected part. `Frame.path` applies the
product formula to these same matrices and realizes the source cocharacter

$$
x=\sum_{\alpha>0,\ a\alpha<0,\ ba\alpha>0}\alpha^\vee
$$

as a homomorphism $C$ on $F^\times$. In particular the roots in the
unitary sum are absolute type A roots. The factor $C(-1)$ is central in
the source Levi, squares to one and satisfies $fg=j\,C(-1)$. Both models
have `extended = false` at every level, so the two relative actions also
satisfy `FullRelative`. The lift conclusion therefore applies with these
same representatives and discrepancy $z=C(-1)^{-1}$, giving $j=fgz$.
