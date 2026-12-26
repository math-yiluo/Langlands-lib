# Framed torsor classes as a presheaf of commutative groups

Let $a$ be a family of parameters over $A$ with a section $x$ of the
family of curves, and let $J$ be a commutative group scheme on the
coefficient scheme, affine, flat and locally of finite presentation.
`rigidifiedGroups X J a x` is the presheaf of commutative groups on
schemes over $A$ whose value at $T$ consists of isomorphism classes of
$J_{a_T}$-torsors with frame at $x_T$. The natural isomorphism
`rigidifiedGroupsForget` identifies the underlying presheaf of sets with
`rigidifiedClasses X J a x` by the identity on representatives.

The key calculation `FramedTorsor.restrict_product` holds for any
commutative square of marks. Pull the contracted product back and transport
along the comparison between the iterated and single base changes of the
group. On the schemes supporting the torsors this keeps the pullback
product map. Under the pullback adjunction the frame maps to the pair of
original frames composed with the change of mark and then with the product
map. This is exactly the restriction of the original product frame.

Thus `restrictClasses_mul` makes restriction multiplicative. It preserves
the identity since the target is a group. The functor laws follow from the
ones on `rigidifiedClasses`. For any two representatives on the same test,
`rigidifiedContraction` provides a contracted product and
`rigidifiedClass_product` identifies the class of every such product with
their product in the presheaf.

This constructs the relative group law for the rigidification of Ngô,
*Le lemme fondamental pour les algèbres de Lie* (2010), §4.5.6 and
Proposition 4.5.7, pp. 62–63. The argument uses neither regularity at the
mark nor a representability hypothesis.
