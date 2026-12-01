# Lattice reductions have the rank of the sheaf

The module `Langlands.Correspondence.Laumon.LatticeReductionRank`, namespace
`Langlands.Henniart.Laumon`, proves `LatticeReductionRankStatement` (module
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`) by the theorem `latticeReductionRank`.

The statement: let `C` be an integral scheme, `U` a nonempty open of `C`, `ℓ` a prime, `Λ` a
field, `F` a lisse `ℓ`-adic sheaf on `U` and `F₀` an étale sheaf of `Λ`-modules on `U` that is a
lattice reduction of `F` (`IsLatticeReduction Λ U ℓ F F₀`). Then

`torsionGenericRank Λ U F₀ = lisseRank ℓ U F`.

Here `torsionGenericRank Λ U F₀` is the dimension of the stalk of `F₀` at the geometric generic
point `Spec K(C)^sep → U` (`curveGeometricGenericPoint`), and `lisseRank ℓ U F` the dimension of
the stalk of `F` at the generic geometric point `Spec K(U)‾ → U` of the scheme `U`
(`genericGeometricPoint`), where `K(U)` is the function field of the scheme `U` and `K(U)‾` its
algebraic closure `AlgebraicClosure K(U)`. The page `LisseTorsionModelInputs.md` explains the
definitions and the role of the statement; this page describes the Lean proof.

## Idea

`IsLatticeReduction` provides bases, indexed by the same `Fin n`, of the generic monodromy
`genericMonodromy C U ℓ F` of `F` over `ℚ̄_ℓ` and of the generic Galois module
`torsionGenericMonodromy Λ U F₀` of `F₀` over `Λ`. Both therefore have dimension `n`. The proof
identifies these two dimensions with the two ranks. Only the bases are used, not the matrices.

## Declarations

| Declaration | Statement |
| --- | --- |
| `finrank_torsionGenericMonodromy` | `Module.finrank Λ (torsionGenericMonodromy Λ U F) = torsionGenericRank Λ U F` for every étale sheaf `F` of `Λ`-modules on `U` |
| `ι_genericPoint` | `U.ι (genericPoint U) = genericPoint C` |
| `functionFieldIso` | an isomorphism `C.functionField ≅ (U : Scheme).functionField` in `CommRingCat` |
| `genericClosureEquiv` | a ring isomorphism `AlgebraicClosure K(U) ≃+* AlgebraicClosure (SeparableClosure K(C))` |
| `genericClosureEquiv_algebraMap` | `genericClosureEquiv U (algebraMap _ _ ((functionFieldIso U).hom a)) = algebraMap K(C) _ a` |
| `genericClosureSpecIso` | the induced isomorphism `Spec (K(C)^sep)‾ ≅ Spec K(U)‾` |
| `genericClosureSpecIso_hom_comp` | `(genericClosureSpecIso U).hom ≫ genericGeometricPoint U = fieldGeometricPoint K(C) K(C)^sep ≫ curveGenericPoint C U` |
| `finrank_genericMonodromy_eq_lisseRank` | `Module.finrank ℚ̄_ℓ (genericMonodromy C U ℓ F) = lisseRank ℓ U F` for every lisse `ℓ`-adic sheaf `F` on `U` |
| `torsionGenericRank_eq_lisseRank` | the statement, with explicit arguments |
| `latticeReductionRank` | `LatticeReductionRankStatement` |

## Proofs

**`finrank_torsionGenericMonodromy`.** The underlying module of `torsionGenericMonodromy Λ U F` is
the fibre of the pullback of `F` along `curveGenericPoint C U : Spec K(C) → U` at
weil-conjectures's Galois point `Scheme.galoisPoint K(C) K(C)^sep`, which is the point
`pointSmallEtale (specAlgebraMap K(C) K(C)^sep)` lifted to the universe of the coefficients.
weil-conjectures's `Etale.upperStarCompUliftSheafFiberIso` identifies the fibre of a pullback at
a lifted geometric point with the fibre of the sheaf at the composite lifted point, here
`curveGeometricGenericPoint U = specAlgebraMap K(C) K(C)^sep ≫ curveGenericPoint C U`;
`uliftSheafFiberIso` identifies the fibre at the lifted point with the fibre at the point itself,
whose dimension is `torsionGenericRank Λ U F`. The composite isomorphism of `Λ`-modules gives
the equality of dimensions (`LinearEquiv.finrank_eq`).

**`ι_genericPoint`.** Mathlib's `genericPoint_eq_of_isOpenImmersion`, for the open immersion
`U.ι`.

**`functionFieldIso`.** The composite of the inverse of
`C.presheaf.stalkCongr (Inseparable.of_eq (ι_genericPoint U))`, from the stalk of `C` at its
generic point to its stalk at `U.ι (genericPoint U)`, and of the stalk map
`U.ι.stalkMap (genericPoint U)` of the open immersion, which is an isomorphism.

**`genericClosureEquiv` and `genericClosureEquiv_algebraMap`.** `AlgebraicClosure K(U)` is an
algebraic closure of `K(U)`, and `AlgebraicClosure (SeparableClosure K(C))` is one of `K(C)`,
since `SeparableClosure K(C)` is algebraic over `K(C)` (Mathlib's instance for the algebraic
closure of an algebraic extension). Mathlib's `IsAlgClosure.equivOfEquiv` extends the ring
isomorphism `K(U) ≃+* K(C)` given by the inverse of `functionFieldIso U` to an isomorphism of these
algebraic closures, compatible with the algebra maps (`IsAlgClosure.equivOfEquiv_algebraMap`).
Applied to `(functionFieldIso U).hom a`, the inverse returns `a` (`Iso.hom_inv_id_apply`).

**`genericClosureSpecIso`.** `Scheme.Spec.mapIso` of the isomorphism of commutative rings given by
`genericClosureEquiv U`; its `hom` is `Spec.map` of `genericClosureEquiv U`.

**`genericClosureSpecIso_hom_comp`.** The open immersion `U.ι` is a monomorphism, so it suffices to
compare the two sides after composing with `U.ι` (`cancel_mono`).
`genericGeometricPoint U` is `Spec.map (algebraMap K(U) K(U)‾) ≫ U.fromSpecStalk (genericPoint U)`
and `curveGenericPoint C U` is `U.fromSpecStalkOfMem (genericPoint C) _`, whose composite with
`U.ι` is `C.fromSpecStalk (genericPoint C)` (`Scheme.Opens.fromSpecStalkOfMem_ι`). On the left,
`U.fromSpecStalk (genericPoint U) ≫ U.ι` is
`Spec.map (U.ι.stalkMap _) ≫ C.fromSpecStalk (U.ι (genericPoint U))`
(`Scheme.SpecMap_stalkMap_fromSpecStalk`), and `C.fromSpecStalk (U.ι (genericPoint U))` is
`Spec.map (C.presheaf.stalkSpecializes _) ≫ C.fromSpecStalk (genericPoint C)`
(`Scheme.SpecMap_stalkSpecializes_fromSpecStalk`). Both sides are then `Spec.map` of a ring
homomorphism `K(C) → (K(C)^sep)‾` followed by `C.fromSpecStalk (genericPoint C)`; on the left the
ring homomorphism is `genericClosureEquiv U ∘ algebraMap K(U) K(U)‾ ∘ (functionFieldIso U).hom`,
on the right `algebraMap K(C) (K(C)^sep)‾`, and they agree by `genericClosureEquiv_algebraMap`.

**`finrank_genericMonodromy_eq_lisseRank`.** Write `G` for the sheaf underlying `F`. The
underlying space of `genericMonodromy C U ℓ F` is the stalk at
`y = fieldGeometricPoint K(C) K(C)^sep` of the pullback of `G` along `f = curveGenericPoint C U`,
viewed as a `ℚ̄_ℓ`-vector space by
`WeilCoefficients.toModuleCat`. The proof builds an isomorphism of this stalk with the stalk of
`G` at `genericGeometricPoint U` as the composite of

1. weil-conjectures's `upperStarStalkIso`, inverted: the stalk of `f^* G` at `y` is the stalk of
   `G` at `y ≫ f`;
2. the identification of the stalks at `y ≫ f` and at `e.hom ≫ genericGeometricPoint U`, for
   `e = genericClosureSpecIso U`, two equal points by `genericClosureSpecIso_hom_comp`
   (`eqToIso`);
3. `upperStarStalkIso` again: the stalk of `G` at `e.hom ≫ genericGeometricPoint U` is the global
   sections over `Spec (K(C)^sep)‾` of `e.hom^* (genericGeometricPoint U)^* G`;
4. weil-conjectures's `globalSectionsUpperStarIso` for the isomorphism `e`: the global sections
   of a pullback along an isomorphism are the global sections of the sheaf, here the stalk of
   `G` at `genericGeometricPoint U`.

The image of this isomorphism under `WeilCoefficients.toModuleCat ℓ` is a `ℚ̄_ℓ`-linear
equivalence between the generic monodromy and `genericStalk ℓ U F`, whose dimension is
`lisseRank ℓ U F` (`LinearEquiv.finrank_eq`).

**`torsionGenericRank_eq_lisseRank`.** Destructure `IsLatticeReduction` into
`E, φ, n, b, b₀, A` and the matrix identities. `Module.finrank_eq_card_basis` for `b₀` and for `b`
gives that the generic Galois module of `F₀` and the generic monodromy of `F` both have dimension
`Fintype.card (Fin n) = n`. Chain these with `finrank_torsionGenericMonodromy` and
`finrank_genericMonodromy_eq_lisseRank`.

**`latticeReductionRank`.** Introduce the arguments of `LatticeReductionRankStatement` and apply
`torsionGenericRank_eq_lisseRank`.
