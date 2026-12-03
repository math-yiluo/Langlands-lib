# Prime-to-p levels on the integral Harris tuples

Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. 5 (1992), §§5–6, printed pp. 390–393 (PDF pp. 18–21), defines the
prime-to-p level in the moduli quadruple `(A, λ, i, η̄)` and the corresponding
maps of levels. The level is a monodromy-invariant orbit of isomorphisms
from the extended PEL module to the rational Tate module away from `p`.
Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*
(2001), §III.1, printed pp. 90–94, uses the same convention of precomposition
on the source of a frame.

`AwayFrame` uses the full tensor-algebra linearity of the Tate module with
its `rationalAction` extending the localized order action. The source is
`A` with left multiplication and the Hodge trace form from
`HarrisKottwitzPrimeLocalDatum`, extended to the prime-to-p adeles. The target
form is the actual Weil pairing pulled back in the second variable by the
image of `λ` in the rational Hom space. It is valued in the away Tate twist.
`FormIso` asks for a linear identification of that twist with the scalar line
that carries the source pairing to the target pairing. The identification
is existential, so there is no chosen trivialization in the level structure.

`AwayLevel` assigns an orbit to every actual geometric point. Each orbit is
represented by a compatible frame. The orbit at the end of every finite
étale path is the postcomposition of the orbit at its start by the actual
Tate transport. At a single point the self-paths give the full monodromy
condition. Paths between points in a connected locally Noetherian component
identify the choices there, and the formulation allows separate choices on
different components. Every index prime to `p` is a unit on the base, so the
finite étale transport uses precisely the away torsion systems.

For an element `g` of the opposite Harris group the source operator is
right multiplication by `g.unop`. Translation along a transporter `g : U → W`
sends the orbit of `η` to the `W`-orbit of `η` composed with this operator.
The condition `g⁻¹ U g ≤ W` is evaluated in the operator group. It ensures
independence from the representative. Inclusion is the arrow with operator
one. The inverse-opposite identification sends an ordinary group element
`h` to `op h⁻¹`. The scalar-extension similitude used to translate a frame
is the published right-multiplication similitude of the Hodge trace form.

On a connected base, `WithAwayLevel.Iso` uses an actual prime-to-p
isomorphism of tuples and asks for equality after acting by its Tate map
at each geometric point. The identity, inverse and composition laws
follow from the rational Tate functor. `WithAwayLevel.connectedClassTower`
takes the quotient by this equivalence. Postcomposition on the Tate side
commutes with every precomposition used for a level arrow, so each
transporter acts on the quotient.

On any locally Noetherian base, `WithAwayLevel.classTower` takes the
product of those class sets over the actual open connected component
schemes, with the given base structure map restricted to each component.
The multiplier in `ℤ_(p)^×` from an isomorphism of tuples can therefore
vary independently by component. Each transporter acts on every factor.
This is the product prescription of Harris–Taylor §III.1, printed p. 90
for rational classes and p. 94 for prime-to-p classes.
