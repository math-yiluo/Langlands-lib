# Trivial inertia off the endoscopic discriminant

On the first cover chart, `chartEndoscopicDiscriminant` evaluates the
endoscopic discriminant at the section components. Its image in the
finite lift field is the product of the root values indexed by the
endoscopic subsystem $S$. This follows from `aeval_endoscopicDiscriminant`
and the image identity of the lift.

Suppose this element avoids the contraction of a prime $q$ of the
normalization. Since the root values are integral, their product agrees
with the image of this element already in the normalization. Each
endoscopic root value therefore remains nonzero in the residue field.
The endoscopic Weyl order divides the ambient Weyl order, so invertibility
of the latter in the constant field gives invertibility of the former
in the residue field.

The Weyl element of each inertia automorphism over the cover field fixes
the reduced vector by `inertia_fixes`. The subsystem has the same two
lattices as the ambient datum. The equality `leviWeyl_sub` realizes this
element in the Weyl group for the subsystem, where the reduced vector
is regular. Applying `toralRegular_free` to that datum gives the identity.
By faithfulness, the inertia automorphism is trivial. In this way
`FiniteLift.inertia_of_endoscopic` also handles primes where a root
outside $S$ vanishes in reduction.
