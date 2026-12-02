# The Galois group of the function field surjects onto the fundamental group

## Setting

For a scheme `Y` and a geometric point `y : Spec Ω ⟶ Y` (`Ω` separably closed),
weil-conjectures' `Scheme.FiniteEtale.fiber y` is the fibre functor at `y` on finite étale
`Y`-schemes; on a connected `Y` its automorphism group `Aut (fiber y)` is the étale fundamental
group `π₁(Y, y)`, a compact topological group (Mathlib's Galois category theory). For a morphism
`f : Y' ⟶ Y`, weil-conjectures' `pullbackPathHom f y : Aut (fiber y) →* Aut (fiber (y ≫ f))`
(module `SixFunctors.ProEtale.Adic.LisseMonodromyExtension`) is the induced homomorphism: an
automorphism `a` acts on the fibre at `y ≫ f` of a finite étale `Y`-scheme `P` as on the fibre
at `y` of the base change `P ×_Y Y'`, through the identification `pullbackFiberIso`
(`FiniteEtale.pullbackPathHom_smul`, true by definition).

For an integral scheme `C` with function field `K` and a nonempty open `U`,
`genericPathHom U : Gal(K^sep/K) →* π₁(U, t̄)` (module
`Langlands.Correspondence.Laumon.LisseLatticeReductionProof`) is the homomorphism at the
geometric generic point `t̄ : Spec K̄ ⟶ Spec K ⟶ U`, with `K̄` the algebraic closure of `K^sep`:
the identification `fieldGaloisToAut K K^sep` of `Gal(K^sep/K)` with `π₁(Spec K, Spec K̄)`
followed by `pullbackPathHom` along `curveGenericPoint C U : Spec K ⟶ U`.

## Main results

**`FiniteEtale.pullbackPathHom_surjective`.** Let `f : Y' ⟶ Y` be a morphism of connected schemes
such that the base change `P ×_Y Y'` of every connected finite étale `Y`-scheme `P` is connected.
Then `pullbackPathHom f y` is surjective for every geometric point `y` of `Y'`.

This is the implication (ii) ⇒ (i) of SGA 1, Exposé V, Proposition 6.9, for the base-change
functor from finite étale `Y`-schemes to finite étale `Y'`-schemes.

Proof: let `π₁(Y', y)` act on the fibres at `y ≫ f` through `pullbackPathHom f y`
(`MulAction.compHom`). This action is natural, since the action of `π₁(Y, y ≫ f)` is, and
continuous, since `pullbackPathHom f y` is (weil-conjectures' `continuous_pullbackPathHom`). It
is transitive on the fibre of every connected `P`: through `pullbackFiberIso` that fibre is the
fibre at `y` of the connected `Y'`-scheme `P ×_Y Y'`, on which `π₁(Y', y)` acts transitively
(`MulAction.exists_smul_eq`). Mathlib's `PreGaloisCategory.toAut_surjective_of_isPretransitive`,
for a compact group acting continuously and naturally on the fibres and transitively on those of
Galois objects, shows that every automorphism of `fiber (y ≫ f)` is the image of some `a`, and
that image is `pullbackPathHom f y a`.

**`genericPathHom_surjective`.** Let `C` be an integral scheme with function field `K` and `U` a
nonempty open of `C` that is locally noetherian and regular. Then
`genericPathHom U : Gal(K^sep/K) → π₁(U, t̄)` is surjective.

This is SGA 1, Exposé V, Proposition 8.2 (for a connected locally noetherian normal scheme `S`
with function field `K`, `π₁(Spec K) → π₁(S)` is surjective), for `S = U`, together with
Proposition 8.1 (`π₁(Spec K) = Gal(K^sep/K)`).

Proof: `fieldGaloisToAut K K^sep` is a homeomorphism (`fieldGaloisToAut_isHomeomorph`, module
`Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut`), in particular surjective. For the
second factor apply `FiniteEtale.pullbackPathHom_surjective` to `curveGenericPoint C U`:
`Spec K` and `U` are connected (`U` is integral, as an open of `C`), and the base change to
`Spec K` of a connected finite étale `U`-scheme is connected by
`FiniteEtale.isConnected_pullback_of_genericPoint_mem_range` (module
`Langlands.AlgebraicGeometry.FiniteEtale.GenericFiberConnected`). Its hypotheses: `U` is
irreducible and locally noetherian, its local rings are integrally closed domains (a regular
scheme is normal, weil-conjectures' `IsRegular.isIntegrallyClosed_stalk`), and
`curveGenericPoint C U` is a preimmersion whose image contains the generic point of `U`
(`curveGenericPoint_isPreimmersion`, `genericPoint_mem_range_curveGenericPoint`, module
`Langlands.Correspondence.Laumon.FiniteLocallyConstantGenericIsoProof`).

## Related results

weil-conjectures' `fundamentalGroupMap_surjective_of_isRegular` (module
`AlgebraicGeometry.FundamentalGroup.DenseOpen`) proves the surjectivity of `π₁(U) → π₁(X)` for
an open immersion `U ⟶ X` with `U` nonempty and `X` connected, locally noetherian and regular.
The generic-point map `Spec K ⟶ U` is a preimmersion. Applying the dense-open theorem to this map
requires the generic point to be open in `U`.

## Sources

- A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer (1971); recomposed annotated edition, Documents Mathématiques 3, SMF
  (2003), arXiv:math/0206203v2, `sga1-arxiv-math-0206203v2`, file
  `/home/taskhub/pilot/literature/Grothendieck et al. - SGA 1, Revetements etales et groupe fondamental (recomposed edition, arXiv math-0206203v2).pdf`,
  SHA-256 `8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`; in Exposé V,
  printed page = PDF page − 16. Used: Proposition 6.9, p. 113 (PDF p. 129), for an exact
  functor `H` between Galois categories compatible with fibre functors, the equivalence of
  (i) the induced map of fundamental groups is surjective and (ii) `H` sends connected objects
  to connected objects; Propositions 8.1 and 8.2, p. 117 (PDF p. 133).
