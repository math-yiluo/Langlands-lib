# Two integral groups with a common adjoint quotient

The translation in the ramified case of Waldspurger §5.4 is by an
integral point of the ambient adjoint group. `CommonAdjoint` records
a quotient morphism of integral models such that both this morphism
and its composite with the covering map are relative adjoint quotients.
The generic groups and the homomorphisms on the generic fibres are
specified as part of the data.

`action_comp` proves that the two actions at a section of the quotient
commute with the covering morphism. Pull back locally along the flat
surjective composite quotient. There the section has a lift and the
identity follows from preservation of products and inverses.
`quotient_comp` uses the same argument for the map to the adjoint
group itself.

`generic_comp` carries the first identity to the original generic
groups. `generic_inner` identifies the automorphism of the generic
quotient with conjugation by the image of the integral section.
`CommonAdjoint.motion` takes rational points and differentials of
the resulting automorphisms. The inverse model maps give both
directions of preservation of the level and the Lie lattice.
`CommonAdjoint.differential` identifies the image of the covering
Lie action with the adjoint action of that same point. These
constructions do not require a rational lift of the section.
