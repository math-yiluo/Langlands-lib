# Tensor and internal hom for lisse Weil sheaves

Let `X` be a scheme over a finite field `k` and let `ℓ` be a prime distinct
from the characteristic of `k`.

`ProEtaleWeilSheaf.tensorIhomDualFunctorIso` identifies tensor with a lisse
Weil sheaf with internal hom from its dual. In Laumon's Fourier transform
this identifies tensor with the Artin–Schreier kernel as an operation on
Weil sheaves (Laumon 1987, (1.2.1.1), p. 141).

The proof first considers the map `N ⊗ Mᵛ → Hom(M, N)`. Pullback along a
weakly étale morphism preserves this map by compatibility with evaluation
and tensor. On a pro-étale cover trivializing `M`, it is the finite free
comparison. Such pullbacks jointly detect isomorphisms.

For the Weil structure, the proof tests the map after uncurrying and
precomposing with the quotient from the ordinary tensor to the relative
tensor. The formula on the ordinary tensor is evaluation of the dual
followed by the scalar action on `N`. Both maps commute with Frobenius.
Biduality for lisse Weil sheaves then gives the stated isomorphism for
`N ⊗ M`.

If `X` is locally of finite type over `k`,
`WeilComplex.tensorLisseCompInclusionIso` uses exactness of internal hom from
the dual to derive the comparison. After inclusion into the derived category
of pro-étale Weil sheaves on `X`, the tensor with a lisse Weil sheaf on
Weil complexes agrees with the functor induced by underived tensor.
