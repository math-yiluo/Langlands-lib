# Replacement of a length-two factor under an exact functor

This module constructs two isomorphisms for a nonzero map into or out of a
representation of length two, and proves two statements about an exact functor
`F : SmoothRep ℂ G ⥤ SmoothRep ℂ H` between categories of smooth complex
representations. `MapsShortExact F` (from `SupportCategoryExactnessReduction`)
means that `F` sends every actual short exact sequence to a short exact
sequence. The declarations are in the namespace `Langlands.Classification`.

## Kernel and cokernel of a nonzero map

Let `A` have length two (`repLength A.representation = 2`) and let
`f : A ⟶ B` be a nonzero intertwiner.

* `kernelIsoSocleOfNotInjective` assumes that `U` is the irreducible socle of
  `A` (`IsIrreducibleSocle`) and that `f` is not injective. It is an
  isomorphism `SmoothRep.kernel f ≅ U`. The kernel and the image of `f` are
  both nonzero and form the actual short exact sequence
  `0 → ker f → A → im f → 0`. Since `A` has length two, both ends are
  irreducible (`isIrreducible_endpoints_of_shortExact_length_two`). The socle
  relation identifies the irreducible subrepresentation `ker f` with `U`
  (`IsIrreducibleSocle.nonempty_equiv_of_subrepresentation`), and the
  definition chooses such an isomorphism.
* `cokernelIsoHeadOfNotSurjective` is the dual. For a nonzero `f : B ⟶ A` that
  is not surjective, with `U` the irreducible head of `A`
  (`IsIrreducibleHead`), it is an isomorphism `SmoothRep.cokernel f ≅ U`. It
  comes from the sequence `0 → im f → A → coker f → 0` and
  `IsIrreducibleHead.nonempty_equiv_of_quotient`.

## Subrepresentations

`isSubrepresentation_of_lengthTwo_replacement` has the following hypotheses:

* `F` is exact;
* `A` has length two (`repLength A.representation = 2`);
* `U` is the irreducible socle of `A` (`IsIrreducibleSocle`);
* `f : A ⟶ B` is a nonzero intertwiner;
* `X` is an irreducible representation of `H` that is a subrepresentation of
  `F.obj A`.

The conclusion is that `X` is a subrepresentation of `F.obj U` or of
`F.obj B`.

Proof. If `f` is injective, then so is `F.map f`, and `X` embeds in `F.obj B`.
Otherwise apply `F` to the short exact sequence `0 → ker f → A → im f → 0`.
If the composite `X → F.obj A → F.obj (im f)` vanishes, the embedding factors
through `F.obj (ker f)`, which `F.mapIso (kernelIsoSocleOfNotInjective …)`
identifies with `F.obj U`. Otherwise the
composite is injective by irreducibility of `X`. Composing it with `F.map` of
the inclusion `im f → B`, which is injective because `F` is exact, embeds `X`
in `F.obj B`.

## Quotients

`isQuotient_of_lengthTwo_replacement` is the dual statement. Here `U` is the
irreducible head of `A` (`IsIrreducibleHead`), `f : B ⟶ A` is nonzero, and `X`
is an irreducible quotient of `F.obj A`. The conclusion is that `X` is a quotient
of `F.obj U` or of `F.obj B`. The proof uses the sequence
`0 → im f → A → coker f → 0`. When `f` is not surjective, a surjection
`F.obj A → X` that vanishes on `F.obj (im f)` descends to `F.obj (coker f)`,
which `F.mapIso (cokernelIsoHeadOfNotSurjective …)` identifies with `F.obj U`. Otherwise its restriction to
`F.obj (im f)` is surjective, and precomposition with the surjection from
`F.obj B` gives the second alternative.

## Source

Mínguez and Sécherre prove that for linked segments `Δ` preceding `Δ'` the
product `Z(Δ) × Z(Δ')` is indecomposable of length two. Its irreducible
subrepresentation is `Z(Δ ∪ Δ') × Z(Δ ∩ Δ')`, and its irreducible quotient is a
subrepresentation of `Z(Δ') × Z(Δ)` (Lemma 5.12, printed p. 693). In the
exhaustion argument that follows, an irreducible subrepresentation of a product
with a linked inverted adjacent pair is shown to embed either into the product
with the pair exchanged, or into the product with the pair replaced by union
and intersection (printed pp. 693–694). With `F` the exact functor of
parabolic induction with the remaining factors, `A = Z(Δ) × Z(Δ')`, and `f` a
nonzero map to `Z(Δ') × Z(Δ)`, the first theorem of this module is that
dichotomy. A. Mínguez and V. Sécherre, *Représentations banales de `GL_m(D)`*,
Compositio Math. 149 (2013), §5.7.
[doi:10.1112/S0010437X12000590](https://doi.org/10.1112/S0010437X12000590)
