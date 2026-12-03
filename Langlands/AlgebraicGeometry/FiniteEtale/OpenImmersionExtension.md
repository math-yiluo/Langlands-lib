# Finite étale covers over a dense open subscheme of a normal scheme

Let `S` be an irreducible, locally Noetherian scheme whose stalks are integrally
closed domains, let `b : X ⟶ S` be an open immersion and let
`t : Spec Ω ⟶ X` be a geometric point (`Ω` algebraically closed). The module
proves three facts about finite étale covers and the pointed fundamental groups
`π₁(X, t)` and `π₁(S, t ≫ b)` of the Library's geometric fibre functors.

* `fundamentalGroupMap_surjective_of_isOpenImmersion`: the map
  `fundamentalGroupMap b t (t ≫ b) rfl ht hs` is surjective.
* `pullbackFunctor_full` and `pullbackFunctor_faithful`: pullback of finite
  étale covers along `b` is full and faithful (faithfulness needs neither the
  open immersion nor normality).
* `exists_pullback_iso_of_ker_smul_eq`: a finite étale cover `Y` of `X` on whose
  geometric fibre at `t` every element of the kernel of `π₁(X, t) → π₁(S, t ≫ b)`
  acts trivially is isomorphic to the pullback along `b` of a finite étale cover
  of `S`.

## Proofs

The helper lemmas compare connectedness in the Galois category of covers with
topological connectedness of the total space: a connected object has connected
total space (a nonempty clopen subset gives a subobject, which must be
everything), and a cover with connected total space is a connected object (a
subobject is a finite étale monomorphism, hence an open and closed immersion,
and a nonempty one is surjective).

For surjectivity, `X` is irreducible as a nonempty open subscheme of `S`. For a
Galois cover `Y` of `S`, `Y` has connected total space; by
`EtaleNormalLocallyIrreducible.irreducibleSpace_of_etale` it is irreducible,
and it maps onto `S` because it is finite étale. Its pullback to `X` is a
nonempty open subscheme of `Y`, so it is irreducible and in particular
connected, hence a connected object of the covers of `X`. The fibre functor at
`t` is transitive on it, and `pullbackFiberEquiv_smul` transports this to
transitivity of `π₁(X, t)` acting through `fundamentalGroupMap` on the fibre of
`Y` at `t ≫ b`. Mathlib's criterion
`PreGaloisCategory.toAut_surjective_of_isPretransitive` then gives
surjectivity.

For full faithfulness, `existsUnique_hom_of_fiber_map` and
`nonempty_iso_of_fiber_equiv` use the Library's equivalence
`geometricContinuousActionEquivalence` between finite étale covers and
continuous finite `π₁`-sets: an equivariant map of geometric fibres comes from
a unique morphism of covers, and an equivariant bijection from an isomorphism.
`pullbackFiberEquiv_comp_hom` records that the fibre bijection of the pullback
is natural in the cover. A morphism of pulled-back covers gives a map of
fibres at `t ≫ b`; it is equivariant for `π₁(S, t ≫ b)` because every element
is the image of an element of `π₁(X, t)`, so it comes from a morphism of
covers of `S`, and the two morphisms agree after pullback because they agree
on fibres. Faithfulness is uniqueness in the same comparison.

For the extension, the section `Descent` treats a surjective group
homomorphism `α : G →* H` and a `G`-set on which the kernel of `α` acts
trivially. `descendedMulAction` lets `h` act through any preimage, and
`descendedMulAction_smul` shows that `α g` acts as `g`. For the continuity
argument, `G` is compact, `H` is Hausdorff, `α` is continuous, and the original
`G`-action on the discrete set is continuous. The stabilizers in `G` are open
subgroups, hence closed and of finite index. The descended stabilizers are
their images under `α`, so they are compact, closed in `H`, and of finite
index by surjectivity. They are therefore open, which proves
`descendedMulAction_continuousSMul`. Applied to `α = fundamentalGroupMap` and
the fibre of `Y` at `t`, this gives a continuous finite `π₁(S, t ≫ b)`-set,
hence a cover `𝒴` of `S` through the inverse of the equivalence. The composite
of the fibre bijection of the pullback of `𝒴` with the fibre bijection of `𝒴`
is `π₁(X, t)`-equivariant, so it comes from an isomorphism of covers of `X`.

## Origin

For `X = Spec K` the generic point of a connected normal locally Noetherian
scheme `S`, SGA 1, Exposé V, Proposition 8.2 (printed pp. 117–118 of the
recomposed edition `sga1-arxiv-math-0206203v2`) proves surjectivity and
identifies the kernel. Let `K^unr` be the compositum in the separable closure
`K^sep` of the finite extensions of `K` unramified over `S`. The kernel is
`Gal(K^sep/K^unr)`, and the target identifies with `Gal(K^unr/K)`.
The surjectivity argument uses that a connected finite étale cover of `S` is
integral. Such a cover stays connected over any nonempty open subscheme of
`S`, giving the dense-open form proved here. The extension criterion and full
faithfulness are the standard translation of these facts through the
equivalence of a Galois category with continuous finite sets over its
fundamental group (SGA 1, Exposé V, §§4–6). The module generalizes the discrete
valuation ring case `dvrGenericMonodromy_surjective` of the module
`Langlands.Shimura.PEL.HarrisTaylorCMDvrMonodromy`.
