# Constructing the relative adjoint action

`RelativeVector.ofPoints` takes an object `X` affine over the base and natural
bijections between maps into `X` and the identity kernel on the split
thickening of each test scheme. It returns a `RelativeVector` with that same
`X` and those same bijections.

On the product of the group scheme and `X`, use the first projection as a
group element, pulled back to the thickening. Conjugate the kernel element
corresponding to the second projection by this group element. Restriction to
the zero section respects products and inverses, so the result still lies in
the kernel. The inverse bijection turns it into the action morphism.

`infinitesimalMap_proj` expresses naturality of projection from the thickening.
Together with naturality of the input bijections it gives the conjugation
formula after precomposition by any pair of points. The identity and
multiplication laws then follow by injectivity of the bijections and the
group laws. `schemeActionOfPointLaws` packages them as a categorical action.

## Origin

This construction derives the action from representability of the functor
in `Langlands.GroupScheme.Lie.RelativeVector`. Its motivation is the adjoint
action in Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §1.1 pp. 8–9, §1.3.3 p. 11 and §2.1 p. 29.
The argument by the universal pair works for any group scheme with the
specified representative.
