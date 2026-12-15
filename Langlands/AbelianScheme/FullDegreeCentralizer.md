# Centralizer of a field action of full degree

Let $B$ be an abelian variety of dimension $g$ over an algebraically closed
field and $M$ a field of degree $2g$ over the rationals acting by rational
endomorphisms. Given a prime $\ell$ invertible in the base field,
`fullDegreeCentralizer` shows that every rational endomorphism commuting
with this action is the image of an element of $M$.

This is a consequence of `RationalTateBimoduleFrame.field`. In that frame
the rational Tate module is $\mathbf Q_\ell\otimes_{\mathbf Q} M$ with its
regular action. A commuting operator is determined by the image $w$ of the
unit, called `RationalTateBimoduleFrame.unitImage`, since its values on pure tensors follow by commutation and linearity.
Thus its action equals multiplication by $w$. Faithfulness of the extended
Tate action gives equality in the scalar extension of the rational
endomorphism algebra. Finally, the endomorphism has zero class modulo the
image of $M$ after extending scalars, hence already over the rationals by
faithful flatness. This argument also applies when the action is given
only up to isogeny.
