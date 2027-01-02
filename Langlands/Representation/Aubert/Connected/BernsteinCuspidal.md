# Regular Ext and the contragredient on cuspidal objects

For a connected reductive group over a nonarchimedean local field, fix a
maximal split torus and a generic cocharacter. Inside the full finite-length
category of smooth complex representations of the rational points, take the
full subcategory of objects satisfying `IsCuspidal`. This is vanishing of
the normalized Jacquet modules at every proper standard parabolic.

`Langlands.Aubert.General.RationalPointFamily.RationalBernsteinCuspidalStatement`
asks for a natural isomorphism between `rationalBernsteinAction` and
`rationalFiniteLengthContragredient` after precomposition with the opposite
of this inclusion. Both outputs lie in the ambient finite-length category.
The definition of the first functor uses the degreewise finite-length
property. There is no simplicity or semisimplicity hypothesis, so the
comparison includes nonsplit cuspidal extensions and the maps between them.

Bernstein, *Representations of p-adic Groups*, notes by Rumelhart, §5.1,
Theorem 31(3), p. 100 (`bernstein-rumelhart-1992-representations`) states the
comparison for irreducible cuspidals. The functorial comparison on supercuspidal
blocks appears in Cheng and Kaletha (`cheng-kaletha-2607-10660-v1`),
Proposition 2.5.3(4), p. 12. The formulation here asks for a single natural
isomorphism on the finite-length cuspidal category. This file states the
comparison without a proof.
