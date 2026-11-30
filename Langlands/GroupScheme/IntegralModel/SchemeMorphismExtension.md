# Extension of scheme morphisms between integral models

Module `Langlands.GroupScheme.IntegralModel.SchemeMorphismExtension`, namespace
`Langlands.GroupScheme.IntegralModel`. All declarations are at an arbitrary universe `u`.

## Statements

Let `R` be a domain with fraction field `K` (`[IsFractionRing R K]`), `G` and `H` group schemes
over `Spec K`, and `M`, `N` integral models of `G` and `H` (`IntegralModel R K G`,
`IntegralModel R K H`). The morphism `f : G.X ⟶ H.X` is a morphism of the underlying schemes
over `Spec K`; it need not be a homomorphism. In both statements the conclusion is a morphism
`φ : M.group.X ⟶ N.group.X` of the underlying schemes over `Spec R` whose base change to
`Spec K` (`(Over.pullback (Spec.algebraMap R K)).map φ`) equals
`M.genericIso.hom.hom.hom ≫ f ≫ N.genericIso.inv.hom.hom`, that is `f` read through the
identifications of `G` and `H` with the generic fibres of `M` and `N`.

- `exists_schemeHom_of_genericCoordinates`: such a `φ` exists if, for every global function
  `b` of the model `N` (an element of `AffineCoordinateRing R N.group.X`), the pull-back along
  `f` of its restriction `N.genericCoordinate b` to `H` is the restriction
  `M.genericCoordinate a` of some global function `a` of `M`.
- `exists_schemeHom_of_integralPoints`: assume moreover that `R` is a Henselian discrete
  valuation ring with separably closed residue field and that `M` is smooth (`M.IsSmooth`).
  Then such a `φ` exists as soon as `f` carries integral points to integral points: for every
  `g ∈ M.integralPoints`, the composite `g ≫ f`, a `K`-point of `H`, lies in
  `N.integralPoints`.

## Mathematical origin

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Corollary 2.10.10 (printed
p. 124), literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`. In the source `k` is a
Henselian discretely valued field with ring of integers `o`, and `O` is the ring of integers of
the maximal unramified extension of `k`. The corollary states: for affine `k`-schemes `X`, `Y`
of finite type with `X` smooth, a smooth `o`-model `𝒳` of `X` and any `o`-model `𝒴` of `Y`, a
morphism `θ : X → Y` extends to a morphism `𝒳 → 𝒴` if and only if `θ(𝒳(O)) ⊂ 𝒴(O)`; the
models are over `o`, and the condition is tested on their `O`-points. The second statement
above is the specialization of the "if" direction to a strictly Henselian discrete valuation
ring `R` in the place of `o`: then the ring `O` of the source is `R` itself, so the test is on
`R`-points; `X`, `Y` are the underlying schemes of the group schemes `G`, `H`. The first step
of the source's proof is the coordinate criterion: `θ` extends if and only if `θ^*` carries
the coordinate ring of `𝒴` into that of `𝒳`; this is the first statement (the direction that
produces an extension). The second step is Lemma 2.10.9 of the source, which the Library proves
as `genericCoordinate_mem_range_of_integral_values`.

## Proof

`exists_schemeHom_of_genericCoordinates`. The models are affine over `Spec R`, and so are `G`
and `H` (each is isomorphic to the generic fibre of its model, an affine scheme). Regard `G` and
`H` as schemes over `Spec R` through `Spec K ⟶ Spec R`; then `f` is a morphism `fR` over
`Spec R`, and the restriction morphisms `rM : G ⟶ M.group.X` (the inverse generic
identification followed by the projection of the fibre product; a private definition of the
module) and `rN : H ⟶ N.group.X` are morphisms over `Spec R`. Let `pM`, `pN` and
`q = fR^* ∘ pN` be the maps of global sections induced by `rM`, `rN` and `fR`
(`affineCoordinatePullback`). The hypothesis says that `q b` lies in the image of `pM`
for every `b`; since `pM` is injective (`genericCoordinate_injective`, a consequence of the
flatness of `M`), the preimages define an `R`-algebra map `g'` from the coordinate ring of `N`
to that of `M` with `pM ∘ g' = q`. A morphism `φ` of affine schemes over `Spec R` inducing `g'`
on global sections is obtained through `Scheme.isoSpec`. Comparing global sections,
`rM ≫ φ = fR ≫ rN`. The required identity of morphisms into the
fibre product `N.group.X ×_{Spec R} Spec K` is checked on its two projections: on the first,
after cancelling the isomorphism `M.genericIso`, it is the identity just proved; on the second,
both sides are morphisms over `Spec K`.

`exists_schemeHom_of_integralPoints`. By the first statement it suffices to show that for
every coordinate `c` of `N`, the function `f^*(N.genericCoordinate c)` on `G` is a model
coordinate of `M`. By `genericCoordinate_mem_range_of_integral_values` (Kaletha–Prasad
Lemma 2.10.9, which uses the smoothness of `M` and the hypotheses on `R`), it suffices that its
value at every point `g ∈ M.integralPoints` lies in the image of `R` in `K`. That value is the
value of `N.genericCoordinate c` at `g ≫ f` (`GroupScheme.affinePointEvaluation_postcomp`,
after identifying `K`-points with `K`-valued points through
`GaloisPointComparison.rationalCoeffEquiv`), which lies in the image of `R` by
`mem_integralPoints_iff_genericCoordinates`, because `g ≫ f ∈ N.integralPoints`.
