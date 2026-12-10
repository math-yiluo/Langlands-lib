# Equivalence of Harish-Chandra modules

`isEquivalent_harishChandraModule` restricts a continuous linear equivalence of Fréchet
representations to their smooth compact-finite spaces and proves that the restricted
equivalence commutes with the compact and complexified Lie actions. The proof uses
the restriction of the group action and the difference quotient characterizing the
Lie action in `IsHarishChandraModuleOf`, as in Knapp (1986), Chapter III, (3.8b),
printed p. 52.

`IsHarishChandraModuleOf.lieAction_eq` gives uniqueness of the complex Lie action
on the Harish-Chandra space of a fixed Fréchet representation. Both actions coincide
with the same derivative on the real Lie algebra, and tensor induction extends
their agreement to the complexification.

An intertwiner maps the span of a compact orbit onto the span of the image orbit,
so it preserves compact finiteness. Continuity and linearity let the intertwiner
pass through the limit of each difference quotient. Induction on the derivative
word and uniqueness of those limits identify the image of every iterated
derivative. Continuity of the corresponding orbit maps is preserved by composition.

The inverse intertwiner restricts by the same argument. The two restrictions
are inverse linear maps. The forward restriction intertwines the compact action
by group equivariance. The difference quotient calculation gives equivariance on
`1 ⊗ X` for each real Lie algebra element `X`, and tensor induction extends it to
the complexified Lie algebra.
