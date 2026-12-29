# Integral extension and generic regularity in a toral frame

The proof of `LaurentExtensionStatement` works with $F=k((t))$, its
separable closure $K$, and their valuation rings $O$ and $R$.

## The discriminant

Pull the regular open back to the given geometric point and apply
`cover_chart` and `regular_chart`. In the split chart this gives the
principal open for the image of `rootDiscriminant`. Its value is the
product of the values of $X$ at the roots by `toralPointAlgHom_linear`.
Every factor is nonzero by `toralRegular_of_toralOrbit`. The point of
$\operatorname{Spec} K$ maps to the unique point of $\operatorname{Spec} F$,
so the regular open pulls back to all of $\operatorname{Spec} F$.

## Extending a chosen frame

The proof of `frame` adapts the argument of `Ngo.Local.DiscFrame` to
strictly Henselian local rings. Choose a member of an étale trivializing
cover above the closed point. Its fibre has a separable point, hence a
rational point over the separably closed residue field. Henselian lifting
of smooth sections gives a section of the cover member. Pull back a frame
along it.

Apply this construction over the integers of the inertia fixed field,
using `fixedFieldIntegers_strictHenselian`. Pulling further to $R$ gives
a frame whose restriction to $K$ differs from the prescribed frame by a
constant group element. Acting by that element already over $R$ gives
`extendFrame`.

## Coordinates and descent

`RegularParameter.integral_iff` bounds every character coordinate of the
given representative. By `mem_sepClosureIntegers_iff_addValuation` this
makes $X$ a lattice map with values in $R$. The symmetric algebra lift
gives a ring homomorphism to $R$ which agrees with the given evaluation
after inclusion into $K$, as checked on linear generators. The pullback
property gives the integral point of the split Cartan space over the disc.
With the extended frame we can now apply the twisted chart and the cover
over $R$. Naturality of the chart and the hypothesis on $c$ identify the
resulting geometric generic point with the pullback of $c$.

Finally `descend` uses affineness of the twisted base. On global functions
the map into $F$ agrees in $K$ with a map into $R$. The valuation on $K$
extends the one on $F$, so these values in $F$ belong to $O$. Restricting
the codomain gives the required morphism on $\operatorname{Spec} O$.
Its composite with the structure map is the identity because this holds
after restriction to the fraction field and $O$ embeds into $F$.
