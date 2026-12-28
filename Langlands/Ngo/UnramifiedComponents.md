# Integral cosets and geometric reduction components

Let $M\to N$ induce the identity on a common generic group over a
nonarchimedean local field. Assume that it presents the relative identity
component and that $M$ has geometrically connected fibres. Over the
integers of the inertia fixed field choose a smooth affine group $W$
and an isomorphism from the base change of $N$ to $W$.
`unramifiedValue` evaluates a section of $W$ using the inverse of this
isomorphism and the generic identification of $N$.

`Langlands.Ngo.UnramifiedComponentsStatement` says that two sections
have the same component after reduction exactly when the first generic
value divided by the second belongs to the unramified integral subgroup
of $M$. Thus a family of sections meeting every reduction component
represents all the unramified integral points of $N$ modulo those of $M$.

This is an internal step in the integral character calculation for
Ngô §§3.9 and 8.2.7. It allows one to compute components on a single
pullback of the section centralizer even when the integral model is
defined by successive base changes.
