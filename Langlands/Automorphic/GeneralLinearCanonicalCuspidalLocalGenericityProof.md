# Local genericity of the summands of the canonical cuspidal `L²([GL_n])`: proof

Module `Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityProof`. The theorem
`Langlands.Automorphic.generalLinearCanonicalCuspidalLocalGenericity` proves
`GeneralLinearCanonicalCuspidalLocalGenericityStatement`.

## Statement proved

Let `E` be a number field, `G = GL_{r+1}` over `E`, and `R` the right regular representation on
the canonical `L²([G])`. Let `P` be an irreducible closed invariant subspace contained in the
cuspidal subspace, `p` a finite place, and `ρ` an irreducible admissible representation of
`GL_{r+1}(E_p)` on `V`. Let `j : V → L²([G])` be a nonzero linear map with range in `P` and
`j (ρ g x) = R (ι_p g) (j x)`. Then `ρ` is `ψ`-generic for every nontrivial unitary additive
character `ψ` of `E_p`.

## Proof

The proof never forms a Hilbert tensor product. It produces one known local occurrence in `P`
and compares `ρ` with it by an abstract isotypy theorem.

1. **Realization of the summand.** Compactness of `𝔸_E / E` is `compactSpace_adeleQuotient`.
   `DiscreteHeckeIsolation.generalLinearCanonicalCuspidalSummandRealization` gives a cuspidal
   operator realization `S` and an injective linear class map `jS` from the cusp forms of `S`
   to `L²([G])`. The closure of the range of `jS` is `P`, and `jS` intertwines the local action
   of `S` at `p` with `canonicalL2LocalAction E r p g`. The latter is by definition
   `R (ι_p g)`.

2. **A known local occurrence.** `cuspidalIrreducibleAdmissibleFiniteSliceExistence` gives an
   irreducible admissible finite slice `A` of `S`. Then
   `CuspidalOperatorRealization.exists_presentation_of_finiteSlice` gives a cuspidal spectral
   presentation `Q` of `S` whose local components are irreducible and admissible at every
   finite place. Let `L = Q.localComponent p`. By `CuspidalSpectralPresentation.localComponent_isCuspidal`
   it is a cuspidal space of forms, and by `localComponent_ne_bot` it is nonzero. Its forms lie
   in the local realization of `S` at `p`: they lie in the slice
   (`FiniteTensorPresentation.localComponent_le`), and the slice lies in the image of `S`
   (the field `le_image` of `CuspidalOperatorRealization.FiniteSlice`). Define

   `j₀ = jS ∘ (S.realization.localFormEquiv p)⁻¹ ∘ (inclusion) : L → L²([G])`.

   It is injective, hence nonzero, and has range in `P`. It satisfies
   `j₀ (L g x) = R (ι_p g) (j₀ x)`. Three facts give this equation: inclusion of local
   realizations commutes with the local actions (`localRealization_inclusion_representation`,
   true by definition), `localFormEquiv` is an intertwiner, and `jS` is equivariant.

3. **Isotypy.** Let `π_P` be the restriction to the complete space `P` of the bounded right
   action `canonicalL2BoundedRightAction`
   (`TraceFormula.IsotypicTrace.restrictAction`). It preserves inner products
   (`restrictAction_inner`, from `RestrictionSplitCentre.inner_canonicalL2RightAction`).
   Irreducibility of `P` makes `P` free of proper nonzero closed invariant subspaces
   (`restrictAction_irreducible`). The orbit maps `y ↦ π_P (ι_p y) x` are continuous
   (`continuous_canonicalL2RightAction_orbit`, `continuous_ofPlace`, and continuity of the
   inverse of `localGLHomeomorph`). Every adelic point is `ι_p y · c` with `c` commuting with
   the image of `ι_p` (`TraceFormula.IsotypicTrace.exists_split`). The group `GL_{r+1}(E_p)` is
   Hausdorff, locally compact and totally disconnected (`FiniteAdelicGL.localGL_flathTopology`).
   It is second countable, by `generalLinear_secondCountableTopology` and
   `finiteCompletion_secondCountableTopology`. It carries the Borel structure and a Haar
   measure. With these inputs, `TraceFormula.IsotypicTrace.isotypic_of_occurrence` applies to
   the known occurrence `j₀` of `L` and to the given occurrence `j` of `ρ`, both corestricted to
   `P`. It gives a linear isomorphism `e : V ≃ L` with `e (ρ g x) = L g (e x)`.

4. **Whittaker functional and change of character.**
   `CuspidalWhittaker.exists_localWhittakerFunctional` gives a nonzero linear form `ℓ` on `L`
   with `ℓ (L u x) = χ_p(u₁₂ + ⋯ + u_{r,r+1}) ℓ x` for upper unitriangular `u`. Here
   `χ_p = CuspidalWhittaker.localCharacter E p` is the local component at `p` of the standard
   character of `𝔸_E / E`. The form `ℓ ∘ e` on `V` is nonzero and has the same equivariance
   for `ρ`.

   `isGeneric_of_localCharacter_functional` finishes the proof. The character `χ_p` is
   nontrivial (`exists_localCharacter_ne_one`) and trivial on the local integers
   (`localCharacter_eq_one`, `FiniteAdelicGL.mem_localIntegers_iff_canonical`).
   `PadicField.TopologicalData.isGeneric_of_functional_trivialOnIntegers` then gives
   `ψ`-genericity for every nontrivial unitary `ψ`. That lemma is stated for the canonical
   topological data of the `p`-adic field `E_p`. `CompletionPadic.completion_topology_eq`
   identifies its topology with the completion topology used by the statement.

The local group instances, the `AddCommGroup` instances on local realizations, and the affine
and smooth instances on the group scheme `GL_{r+1}` are activated locally, as in the modules
they come from. The main theorem needs `maxHeartbeats 1000000`.

## Comparison with the literature

The statement restates the local genericity of cuspidal automorphic representations of `GL_n`.
The sources are Shalika, *The multiplicity one theorem for `GL_n`*, Ann. of Math. (2) 100
(1974), Theorem 5.9, printed p. 188, and the introduction, printed p. 173 (registered as
`shalika-1974-multiplicity-one`). In Getz–Hahn, *An Introduction to Automorphic
Representations* (registered as `getz-hahn-2024-automorphic-representations`), the results are
Theorem 11.3.6 (printed p. 298), the remark after (11.6) (printed p. 297), and Exercises 11.1
and 11.3 (printed p. 314).

Those passages concern the genericity of the local components `π_p` of a cuspidal automorphic
representation. To pass from them to an arbitrary `ρ` with a nonzero equivariant map `j` into
`P` takes a further step, recorded in the derivation in the Markdown of the statement. Since
`GL_{r+1}(E_p)` is of type I (Getz–Hahn, Theorem 3.10.2), the product theorem invoked in the
proof of Getz–Hahn, Theorem 6.6.1 gives `P ≅ H_p ⊗̂ H^p`, with `H_p` an irreducible unitary
representation of `GL_{r+1}(E_p)` and `H^p` one of the group away from `p`. A suitable partial
inner product `H_p ⊗̂ H^p → H_p` composed with `j` is nonzero and equivariant. Because `ρ` is
smooth, the composite corestricts to a nonzero equivariant linear map `V → H_p^sm`, where
`H_p^sm` is the smooth subspace of `H_p`. `H_p^sm` is irreducible and admissible (Getz–Hahn,
Proposition 5.3.8 and Theorem 5.3.9). So irreducibility, applied to this corestriction, gives
`ρ ≅ H_p^sm`, and the uniqueness of the factorization cited there gives `H_p^sm ≅ π_p`.

The Lean proof replaces this step and forms no Hilbert tensor product. It uses
`TraceFormula.IsotypicTrace.isotypic_of_occurrence`, a Hilbert-space analogue of the isotypy
argument in the proof of Flath's Theorem 1 (Flath 1979, printed pp. 179–180, registered as
`flath-1979-tensor-products`). That proof treats smooth representations of a product of two
totally disconnected groups. The Library theorem takes one known local occurrence as a
hypothesis, and step 2 supplies that occurrence. It then compares `ρ` with this occurrence
`L` directly, so `ρ ≅ L`. `L` is an actual smooth local component of cusp forms.

The Whittaker functional of step 4 comes from the Whittaker coefficient of a nonzero cusp form
in `L`, as in the global Whittaker expansion. The change of character follows Getz–Hahn,
Exercise 11.1 and Lemma C.1.1 (printed p. 552). Every nontrivial continuous character of `E_p`
is `x ↦ χ(a x)` for a unit `a` (`PadicField.TopologicalData.exists_unit_scale_eq`), and
`PadicField.TopologicalData.isGeneric_iff_character` transfers genericity between such
characters.
