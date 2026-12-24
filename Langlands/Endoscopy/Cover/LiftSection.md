# A section of the orbit lifts

`Langlands.Endoscopy.Cover.LiftSection` proves
`CoverDatum.isOpenQuotientMap_forgetLift` for the lift group in
`Langlands.Endoscopy.Cover.DoubleCover`. This is the projection before the
sign quotient in the signed presentation of Kaletha, *On L-embeddings and
double covers of tori over local fields* (2026), §3.1, Definition 3.1.1
and Remark 3.1.3, pp. 1237–1238. The proof below gives a section continuous
at the identity by an explicit calculation in the splitting field.

For a label at $a$ write $z$ for its value on the rational point $t$.
Galois equivariance of `pointValues` puts $z$ in the field of the
stabilizer of $a$. At an asymmetric index the coordinate $z$ itself lifts
the value. At a symmetric index choose $\sigma$ taking $a$ to $-a$.
Equivariance and the negation law give $\sigma z=z^{-1}$. We need a
nonzero element $x$ of the stabilizer field with $x=z\sigma x$.

* If $z\ne -1$, take $x=(1+z)/2$. This expression takes the value $1$ at
  $z=1$.
* If $z=-1$, the finite Galois correspondence gives an element $y$ of the
  stabilizer field moved by $\sigma$, since $\sigma$ lies outside the
  stabilizer. Conjugation by $\sigma$ preserves the stabilizer and
  $\sigma^2$ belongs to it. Thus $x=\sigma y-y$ lies in the same field,
  is nonzero and satisfies $\sigma x=-x$.

`continuous_value` expresses evaluation as extension of coefficients,
the homeomorphism on affine points for base change, application of the
character morphism, and evaluation on the multiplicative group. These
maps are continuous in the evaluation topology. Consequently at each
symmetric index the first formula applies on a neighborhood of the
identity and gives continuity there. The product of the coordinate
sections and the identity on the torus defines a section of `forgetLift`
through the identity.

The section proves surjectivity. Its continuity at the identity implies
that the image of each identity neighborhood is an identity neighborhood.
The open map criterion for group homomorphisms gives openness everywhere.
Continuity of `forgetLift` itself follows from the subspace and product
topologies.
