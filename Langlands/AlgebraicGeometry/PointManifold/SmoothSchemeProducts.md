# Open subschemes and products of smooth scheme points

Let `K` be a complete nontrivially normed field and `X`, `Y` schemes over
`Spec K`, smooth of relative dimensions `n` and `m`. All point spaces carry the
atlas `smoothSchemePointCharts` of the module `SmoothSchemePoints`.

An open subscheme `openOver K X U` is smooth of relative dimension `n` by
`smoothOfRelativeDimension_openOver`. Open immersions are smooth of relative
dimension zero, and relative dimensions add under composition. The relative
product `X ⊗ Y` is smooth of relative dimension `n + m` by
`smoothOfRelativeDimension_tensor`, since its second projection is a base
change of the structure morphism of `X`.

The lemmas `exists_affineRationalPoint` and `exists_rationalPoint_lift`
transfer `exists_affineOpenPoint` and `openPointLift` along
`rationalPointEquiv`. An identity-test point factors through an affine open
subscheme and through every open subscheme containing the image of the
closed point. The lemma `isLocalDiffeomorph_openOverι` uses étaleness of
open immersions to give local analytic inverses on points.

The theorem `contMDiff_ringPointPair` proves analyticity of the pairing
`RingPoint K X K × RingPoint K Y K → RingPoint K (X ⊗ Y) K` for affine `X`
and `Y` with their regular atlases. By `contMDiff_iff_regularAnalytic` it
suffices that each global regular function on the product has analytic
values along the pairing. The theorem `exists_affine_product_sections_equiv`
presents the ring of these functions as the tensor product of the coordinate
rings. A pure tensor of functions `a` and `b` evaluates as the product of
the analytic functions `(p, q) ↦ a(p)` and `(p, q) ↦ b(q)`. Tensor induction
gives analyticity for every function.

By `rationalPointEquiv_lift`, pairing commutes with the comparison to
identity-test points. The theorem `contMDiff_rationalPointPair_affine`
transfers analyticity to those points with
`smoothAffineRationalPointDiffeomorph`. For `contMDiff_rationalPointPair`,
one chooses affine open subschemes through the two points and takes local
analytic inverses of their inclusions. Near the pair, these inverses followed
by the affine pairing and the product inclusion agree with the original
pairing.

This is an internal construction from the Library's analytic atlases and
Mathlib's smooth morphisms.
