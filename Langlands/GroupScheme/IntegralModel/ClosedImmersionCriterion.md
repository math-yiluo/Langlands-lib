# A closed-immersion criterion for integral models

Module `Langlands.GroupScheme.IntegralModel.ClosedImmersionCriterion`, namespace
`Langlands.GroupScheme`. All declarations are at an arbitrary universe `u`.

## Statements

- `isIso_of_isIso_comp_of_mono`: in any category, if `f ≫ g` is an isomorphism and `g` is a
  monomorphism, then `f` is an isomorphism.
- `factorInsertion P i`: for a finite family `P : Fin n → GroupScheme B` and an index `i`, the
  morphism `(P i).X ⟶ (∏ᶜ P).X` whose `i`-th coordinate is the identity and whose other
  coordinates are the unit. `factorInsertion_π` states that it is a section of the `i`-th
  projection, the instance `isImmersion_factorInsertion` that its underlying morphism of
  schemes is an immersion, and `factorInsertion_orderedMultiplication` that its composite with
  the ordered multiplication `RelativeRoot.orderedMultiplication j` of homomorphisms
  `j r : P r ⟶ G` is `j i`.

The next three statements concern a domain `R` with fraction field `K` and morphisms in the
category `Over (Spec R)`; "the generic fibre of `a` is an isomorphism" means that the base
change `(Over.pullback (Spec.algebraMap R K)).map a` is an isomorphism.

- `isOpenImmersion_of_isImmersion_comp`: let `a : X ⟶ C` and `c : C ⟶ N` be morphisms over
  `Spec R` with `c` a closed immersion and `C` flat over `Spec R`. If `a ≫ c` is an immersion
  and the generic fibre of `a` is an isomorphism, then `a` is an open immersion. Here `K` is
  the fraction field of `R` (`[IsFractionRing R K]`), as in the other statements; the
  statement fails for an arbitrary `R`-algebra `K` in place of the fraction field.
- `smooth_of_isOpenImmersion_of_isIso_pullback`: let `R` be a discrete valuation ring with
  algebraically closed residue field, `C` a group scheme over `Spec R` that is flat and
  locally of finite type, `X` a smooth scheme over `Spec R` with an `R`-point, and
  `a : X ⟶ C` a morphism over `Spec R` that is an open immersion with generic fibre an
  isomorphism. Then `C` is smooth over `Spec R`.
- `isIso_and_smooth_of_isImmersion_comp` (scheme form of Kaletha–Prasad Lemma 8.5.5): let
  `R` be a Henselian discrete valuation ring with algebraically closed residue field, `X` a
  smooth affine scheme over `Spec R`, `C` a flat affine group scheme over `Spec R` locally of
  finite type, and `a : X ⟶ C`, `c : C ⟶ N` morphisms over `Spec R` with `c` a closed
  immersion. If `a ≫ c` is an immersion, the generic fibre of `a` is an isomorphism and every
  `R`-point of `C` lifts through `a`, then `a` is an isomorphism and `C` is smooth over
  `Spec R`. Neither `X` nor `a` need carry a group structure.

The remaining statements are in namespace `IntegralModel`, for a domain `R` with fraction
field `K` and integral models (flat, affine, of finite type over `Spec R`, with a chosen
identification of the generic fibre) of `K`-group schemes.

- `Hom.genericIso_inv_comp`: for a model morphism `φ : M ⟶ N` extending `j : H ⟶ G`, the
  base change of `φ` to `Spec K`, preceded by the inverse identification of `H` with the
  generic fibre of `M`, equals `j` followed by the inverse identification for `N`.
- `Hom.exists_comp_eq_of_isClosedImmersion`: let `c : C ⟶ N` and `φ : M ⟶ N` be model
  morphisms extending the same `j`, where `C` and `M` are models of `H` and the underlying
  morphism of `c` is a closed immersion. Then there is a model morphism `ψ : M ⟶ C` extending
  the identity of `H` with `ψ ≫ c = φ`.
- `Hom.isClosedImmersion_of_isImmersion` (**Kaletha–Prasad Lemma 8.5.5**, single-factor
  form): let `R` be a Henselian discrete valuation ring with algebraically closed residue
  field, `j : H ⟶ G` a homomorphism of `K`-groups whose underlying morphism is a closed
  immersion, `M` a smooth model of `H`, `N` a model of `G`, and `φ : M ⟶ N` a model
  morphism extending `j`. If the underlying morphism of `φ` is an immersion and every point
  of `H(K)` whose image under `j` lies in `N(R)` lies in `M(R)`
  (`N.integralPoints.comap (rationalPoints.map j) ≤ M.integralPoints`), then the underlying
  morphism of `φ` is a closed immersion.
- `Hom.isClosedImmersion_of_isOpenImmersion_orderedMultiplication` (**Kaletha–Prasad
  Lemma 8.5.5**, product form): with `R` as above, let `M i` (`i : Fin n`) be smooth models of
  `K`-groups `H i` and `φ i : M i ⟶ N` model morphisms extending homomorphisms
  `j i : H i ⟶ G` whose underlying morphisms are closed immersions. If the ordered
  multiplication `∏ M i ⟶ N` of the `φ i` is an open immersion and, for each `i`, every point
  of `(H i)(K)` whose image lies in `N(R)` lies in `(M i)(R)`, then the underlying morphism of
  each `φ i` is a closed immersion.

## Mathematical origin

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Lemma 8.5.5 (printed p. 312),
literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`. The source states it for
smooth affine `O`-group schemes of finite type `X, X₁, …, Xₙ` with morphisms `Xᵢ → X` such
that (1) the generic fibres `Xᵢ ×_O k → X ×_O k` are closed immersions, (2)
`X(O) ∩ Xᵢ(k) = Xᵢ(O)`, and (3) the product morphism `∏ Xᵢ → X` is an open immersion; the
conclusion is that each `Xᵢ → X` is a closed immersion. The product form above is this
statement, with the following differences in the hypotheses:

- the target model `N` need not be smooth;
- only the inclusion `X(O) ∩ Xᵢ(k) ⊆ Xᵢ(O)` of (2) is assumed (the other inclusion always
  holds);
- the base is a Henselian discrete valuation ring with algebraically closed residue field, as
  is the ring of integers of the maximal unramified extension in the setting of the source
  (whose residue field is perfect).

The single-factor form replaces (3) by the weaker hypothesis that `φ` is an immersion, which
is what the proof of the source uses: (3) enters only to make each `Xᵢ → X` an immersion,
and the product form derives this through `factorInsertion`.

The scheme form `isIso_and_smooth_of_isImmersion_comp` isolates the steps of the source's
proof after the schematic closure `Xᵢ′` of the generic fibre of `Xᵢ` in `X` has been formed:
`Xᵢ → Xᵢ′` is an open immersion, `Xᵢ′` is smooth, and `Xᵢ(O) = Xᵢ′(O)` makes `Xᵢ → Xᵢ′` an
isomorphism. It needs no group structure on the source, so it also applies to products of
models mapped by ordered multiplication.

In the source, the step "The smoothness of `Xᵢ` implies the smoothness of `Xᵢ′`" is a
translation argument on the special fibre; here it is the Library lemma
`Langlands.GroupScheme.smooth_of_nonempty_smoothLocus` (module
`Langlands.GroupScheme.Lie.SmoothOpenSubgroup`): a locally finite-type group scheme over an
algebraically closed field whose smooth locus is nonempty is smooth.

## Proof

`isIso_of_isIso_comp_of_mono`. The morphism `inv (f ≫ g) ≫ f` is a section of `g`, so `g`
is a split epimorphism and a monomorphism, hence an isomorphism, and so is `f`.

`factorInsertion` and its lemmas. The insertion is defined through the Library equivalence
`RelativeRoot.finiteProductPointsEquiv` between morphisms into the product and families of
morphisms into the factors, applied to `Pi.mulSingle i (𝟙 _)`. Composing with the `i`-th
projection gives the identity (`finiteProductPointsEquiv_symm_π`), which is an immersion, so
the insertion is an immersion by `IsImmersion.of_comp` (if `f ≫ g` is an immersion, then so is
`f`); the projection itself need not be separated over an arbitrary base. Composing with the
ordered multiplication gives the ordered product of the family
(`finiteProductPointsEquiv_symm_orderedMultiplication`), in which every factor other than the
`i`-th is the unit (`List.prod_map_eq_pow_single`, `MonObj.one_comp`).

`Hom.genericIso_inv_comp`. A rearrangement of the compatibility square `generic_comm` of the
model morphism.

`Hom.exists_comp_eq_of_isClosedImmersion`. Write `M_K` and `C_K` for the base changes of `M`
and `C` to `Spec K`. Let `p : H ⟶ M` be the identification `H ≅ M_K` given by
`M.genericIso.inv` followed by the projection `M_K ⟶ M`, and let `h : H ⟶ C` be
`C.genericIso.inv` followed by the projection `C_K ⟶ C`; both are morphisms over `Spec R`
(`baseChangePointsEquiv`, `baseChangePointsEquiv_left`). The projection `M_K ⟶ M` is the base
change of `Spec K ⟶ Spec R` along the structure morphism `M ⟶ Spec R`. The morphism
`Spec K ⟶ Spec R` is scheme-theoretically dominant
(`isSchemeTheoreticallyDominant_specAlgebraMap`) and `M` is flat over `R`, so the projection
is scheme-theoretically dominant by flat base change, and so is `p`, which is an isomorphism
followed by this projection. By `Hom.genericIso_inv_comp` for `φ` and
`c`, `p ≫ φ = h ≫ c`, so the Library lemma `exists_over_factor_of_schematic_precomp` gives
`a : M ⟶ C` over `Spec R` with `a ≫ c = φ`. Since `c` is a monomorphism and `a ≫ c` is a
homomorphism, `a` is a homomorphism (`SchematicClosureConstruction.isMonHom_of_comp_mono`).
Its generic fibre is the composite of the identifications of the generic fibres, which is
checked after composing with the monomorphism given by the generic fibre of `c`; this is the
compatibility of `ψ` with the identity of `H`.

`isOpenImmersion_of_isImmersion_comp`. Factor the immersion `a ≫ c` as a closed immersion
`e` into the open subscheme `coborderRange (a ≫ c)` of `N` followed by its inclusion `o`
(`Scheme.Hom.liftCoborder`). The morphism `ℓ : X ⟶ C ×_N coborderRange (a ≫ c)` induced by
`a` and `e` is a closed immersion, since its composite with the second projection is `e`. The
fibre product is an open subscheme of `C`, hence flat over `Spec R`, and the generic fibre of
`ℓ` is an isomorphism: its composite with the generic fibre of the monomorphism
`C ×_N coborderRange (a ≫ c) ⟶ C` is that of `a` (`isIso_of_isIso_comp_of_mono`). By the
Library lemma `isIso_of_isClosedImmersion_of_isIso_pullback`, `ℓ` is an isomorphism, so `a`,
which is `ℓ` followed by the first projection, is an open immersion.

`smooth_of_isOpenImmersion_of_isIso_pullback`. The generic fibre of `C` is isomorphic over
`Spec K` to that of `X`, hence smooth. The special fibre of `a` is an open immersion
(`Scheme.pullback_map_isOpenImmersion`) from the special fibre of `X`, which is smooth, so
the smooth locus of the special fibre of `C` (a group scheme over the algebraically closed
residue field) contains the image of the special-fibre point of the given `R`-point of `X`
(`Scheme.Hom.preimage_smoothLocus_eq`) and is nonempty. By the Library lemma
`smooth_of_nonempty_smoothLocus`
the special fibre of `C` is smooth, and the Library lemma
`Langlands.AlgebraicGeometry.smooth_of_generic_special_fibers` shows that `C` is smooth over
`Spec R`.

`isIso_and_smooth_of_isImmersion_comp`. By `isOpenImmersion_of_isImmersion_comp`, `a` is an
open immersion. The unit of `C` lifts to an `R`-point of `X`, so
`smooth_of_isOpenImmersion_of_isIso_pullback` shows that `C` is smooth. The Library
integral-point criterion
`IntegralModel.IntegralPointIsoCriterion.isIso_of_isIso_baseChange_of_forall_exists_comp_eq`
(flat affine source, smooth affine target, generic isomorphism, surjectivity on `R`-points,
over a Henselian discrete valuation ring with algebraically closed residue field) then shows
that `a` is an isomorphism.

`Hom.isClosedImmersion_of_isImmersion`. Let `c : C ⟶ N` be the schematic closure of `H` in
`N` (`SchematicClosureConstruction.closureModel` and `closureModelHom`, a closed subgroup by
`closureModelHom_isSchematicClosure`), and `ψ : M ⟶ C` the factorization of `φ` given by
`Hom.exists_comp_eq_of_isClosedImmersion`, with underlying morphism `a`. The generic fibre of
`a` is an isomorphism, because `ψ` extends the identity of `H`. By
`Hom.integralPoints_eq_comap` for the closed subgroup `c`, the integral points of `C` are the
points of `H(K)` that are integral in `N`; by the hypothesis they are integral points of `M`,
so every `R`-point of `C` lifts through `a` (`integralPointMap_injective`,
`integralPointMap_naturality`). Since `a ≫ c = φ` is an immersion,
`isIso_and_smooth_of_isImmersion_comp` shows that `a` is an isomorphism. Hence `φ = a ≫ c`
is an isomorphism followed by a closed immersion.

`Hom.isClosedImmersion_of_isOpenImmersion_orderedMultiplication`. By
`factorInsertion_orderedMultiplication`, the underlying morphism of `φ i` is the insertion of
the `i`-th factor, an immersion, followed by the ordered multiplication, an open immersion;
so it is an immersion and the single-factor form applies.
