# Characteristic polynomials of Lie actions over local rings

Let $A$ be an abelian scheme over $\operatorname{Spec} R$ and let a ring $O$ act on
$A$ by endomorphisms. The action `CM.localAction` on the module of global sections
of $\operatorname{Lie} A$ is obtained by taking the Lie map of each endomorphism
and applying `moduleSpecΓFunctor`. The scalars are in $R$ via the canonical
identification with global functions on the spectrum. This construction works over
any commutative ring $R$.

When $R$ is local, the module of Lie sections is finite free. Indeed, take a member
of the trivializing cover from `lieFiniteLocalBasisData` containing the closed
point. This open equals the whole spectrum. Evaluating `localSectionCoordinates`
on the whole spectrum gives coordinates indexed by a finite type. Applying the
ring isomorphism `Scheme.ΓSpecIso` to each coordinate yields an $R$-linear
isomorphism with a finite power of $R$. This proves `CM.lieSectionsFree` and
`CM.lieSectionsFinite`.

Write $P_{A,x}$ for the characteristic polynomial of the action of $x\in O$ on
these sections. Two comparisons allow us to use this polynomial on different
models and fibres.

* `CM.charpoly_iso` gives $P_{A,x}=P_{B,x}$ for an isomorphism $A\simeq B$
  intertwining the two actions of $x$. Applying the Lie functor and global
  sections to the intertwining square exhibits the linear maps as conjugate.
* `CM.charpoly_baseChange` gives $f(P_{A,x})=P_{A_S,x}$ for every ring map
  $f:R\to S$ between local rings, where $A_S$ carries the pulled-back action.
  The Lie sheaf is quasi-coherent by its finite local basis. Hence
  `affineScalarSectionsIso` identifies scalar extension of its sections with
  sections of its pullback. Compose this with the isomorphism on sections
  induced by `lieBaseChangeIso`. Naturality of both maps shows that the extended
  linear map is conjugate to the Lie action on $A_S$. The formula follows from
  `LinearMap.charpoly_baseChange` and invariance under conjugation.

In particular, for a discrete valuation ring we can use the same polynomial over
the ring to compare a characteristic polynomial over the fraction field with
one over the residue field. The comparison allows the map to the fraction field
because it imposes no locality condition on $f$.
