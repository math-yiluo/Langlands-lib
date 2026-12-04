# Realizing a prescribed integral monodromy lattice

Throughout, `ℓ` is a prime, `E` is a finite extension of `ℚ_ℓ` inside the
chosen algebraic closure `ℚ̄_ℓ = PadicAlgCl ℓ` (`FiniteIntermediateField ℓ`),
and `𝒪_E = integers ℓ E.1` is its ring of integers with the subspace topology
of `ℚ̄_ℓ`. For a scheme `X` in universe `u`, an integral module object on `X`
is a module object over the condensed ring object of `𝒪_E`
(`condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X`) in abelian
sheaves on the pro-étale site of `X`. Its scalar extension along the
coefficient inclusion `integersToPadicAlgCl ℓ E : 𝒪_E → ℚ̄_ℓ` is
`Mod.extendScalars (coefficientMap (integersToPadicAlgCl ℓ E) X)`, and an
adic sheaf `F` is regarded as a module object over the condensed ring of
`ℚ̄_ℓ` through `adicSheafEquivCondensedMod ℓ X`.

The module constructs an integral lattice in an adic sheaf from a
trivialization whose transition matrices have integral entries, and applies
this to a lisse sheaf whose monodromy matrices in a basis of a geometric stalk
are integral. The construction is the gluing of free lattices along a
pro-étale cover, in the form of `hasSpecifiedFreeLattice_of_isDefinedOver`
(module `Langlands.AlgebraicGeometry.CondensedLatticeDescent`). In terms of
representations of the fundamental group, the result is the familiar
`𝒪_E`-lattice spanned by a basis of the stalk in which the monodromy matrices
are integral; the module realizes it as a lattice sheaf whose local basis
over the universal cover has the prescribed transition entries.

## Main declarations

- `loopEntries U t A hC`: for a universal cover family `U`, a geometric point
  `t` and a family `A : Aut (fiber t) → Matrix (Fin n) (Fin n) 𝒪_E` with
  continuous entries (`hC`), the matrix of continuous functions on the overlap
  `U.cover t ×_Y U.cover t` whose `(i, j)` function sends `z` to the `(j, i)`
  entry of `A (U.loop t z)`, the matrix of the loop of `z`. It is continuous
  because the loop map `U.loop t` is (`continuous_loop`).

- `exists_integralModel_of_integralTransitions`. Hypotheses: `p : W ⟶ Y` is
  weakly étale, surjective and quasi-compact; `F` is an adic sheaf on `Y`;
  `ε : p^* F ≅ ⨁_{Fin n} 1` is a trivialization of its pullback; and
  `s s' : Fin n → Fin n → C(W ×_Y W, 𝒪_E)` are continuous functions such that
  at every point `z` of the overlap the `(j, i)` entry of the transition
  matrix `transitionMatrix ε` (first projection, second projection) is
  `s i j z`, and the `(j, i)` entry of the transition matrix in the opposite
  order is `s' i j z`. Conclusion: there are an integral module object `M` on
  `Y` and an isomorphism `b` from the free module object of rank `n` on `W` to
  the pullback of `M` along `p` such that `M` is locally free, the scalar
  extension of `M` to `ℚ̄_ℓ` is isomorphic to `F`, and the `(j, i)` entry
  (`Mod.finFreeEntry`) of the transition `finiteFreeTransitionOnOverlap` of
  `b` with itself on `W ×_Y W` is the scalar given by the section `s i j`.

- `exists_integralModel_of_monodromyMatrices`. Hypotheses: `Y` is locally
  Noetherian, quasi-compact, regular and connected; `Ω` is a field and
  `t : Spec Ω̄ ⟶ Y` a geometric point; `F` is a lisse sheaf on `Y`; `b` is a
  basis of its stalk at `t`; and `A : Aut (fiber t) → Matrix (Fin n) (Fin n) 𝒪_E`
  satisfies: the matrix in `b` of the monodromy action
  `(universalLisseMonodromy ℓ Y Ω).rep t F σ` is the image of `A σ` in
  `ℚ̄_ℓ`, for every `σ`. Write `U = Scheme.universalCovers Y Ω`. Conclusion:
  there are an integral module object `M` on `Y` and an isomorphism `b₀` from
  the free module object of rank `n` on the universal cover `U.cover t` to the
  pullback of `M` along `U.proj t` such that `M` is locally free, the scalar
  extension of `M` is isomorphic to `F`, and there are continuous functions
  `s` on the overlap with `s i j z = A (U.loop t z) j i` (the matrix of the
  loop of `z`) for which the `(j, i)` entry of the transition of `b₀` with
  itself is the scalar given by `s i j`.

## Proof of `exists_integralModel_of_integralTransitions`

The single arrow `p` is a pro-étale cover of `Y` (`singleCover p`), and the
adic trivialization gives the local frame `adicCondensedBasis ℓ ε` of the
condensed module of `F` over it.

1. `isDefinedOver_adicCondensedTransition`: by `adicCondensedTransition_hom`
   (module `Langlands.AlgebraicGeometry.AdicCondensedMatrix`) the transition of
   the adic frame over a pullback square of `p` with itself is the condensed
   free map of the transition matrix; by
   `adicCondensedFreeMap_integral_entry` each of its entries is the image of
   the section of a continuous `𝒪_E`-valued function, so
   `isDefinedOver_of_finFreeEntry` shows that the transition is defined over
   `𝒪_E`.
2. `finiteFreeTransition_inv_eq_flip`: the inverse of the transition over a
   pullback square is the transition over the flipped square. Both sides
   unfold (`finiteFreeTransition_inv_eq`, `finiteFreeTransition_hom_eq`) to
   the same composite once the commutativity proof inside `upperStarCongr` is
   rewritten to the same term. With step 1 for `s` and for `s'`, this gives
   `isDefinedOver_adicCondensedBasis`: the transition and its inverse are
   defined over `𝒪_E`.
3. `hasSpecifiedFreeLattice_adicCondensedBasis` applies
   `hasSpecifiedFreeLattice_of_isDefinedOver` to the single cover; the
   injectivity hypothesis on the free module objects is
   `mono_extendRestrict_unit_finiteFree` (module
   `Langlands.AlgebraicGeometry.SpecifiedFreeLatticeTransition`). The result
   is an integral module object `M` with an inclusion into the restriction of
   scalars of `F`, whose adjoint is an isomorphism from the scalar extension of
   `M` to `F`, and a basis of the pullback of `M` to the member of the cover
   that is carried by the inclusion to the integral span of the adic frame.
4. `exists_integralModel_of_hasSpecifiedFreeLattice` turns this into the
   statement over `p`. The member of the single cover is `p` up to unfolding
   the cover structure, and `exists_basis_of_heq` moves the basis from the
   member of the cover to `p` by substitution (the domain and the morphism are
   compared by `Eq` and `HEq`, and the adic trivializations by `HEq`). Local
   freeness of `M` is `isLocallyFree_of_isFree_upperStar`, and
   `extendScalars_transition_of_basis` applies
   `extendScalars_map_finiteFreeTransitionOnOverlap`: the scalar extension of
   the overlap transition of the integral basis is the overlap transition of
   the adic frame.
5. Finally, `finiteFreeTransitionOnOverlap_adicCondensedBasis` identifies the
   overlap transition of the adic frame with the condensed free map of the
   transition matrix, `adicCondensedFreeMap_integral_entry` computes its
   entries from `s`, and `finFreeEntry_of_extendScalars` recovers the entries
   of the integral transition from their images, using that the coefficient
   map from `𝒪_E` to `ℚ̄_ℓ` is a monomorphism.

## Proof of `exists_integralModel_of_monodromyMatrices`

1. `exists_monoidHom_of_prescribedMatrices` makes the images of the matrices
   `A σ` a monoid homomorphism `R` into the matrices over `ℚ̄_ℓ`
   (`IntegralMatrices.monoidHomOfPrescribedMatrices`, module
   `Langlands.Correspondence.Laumon.PrescribedIntegralMonodromy`), and
   `continuous_monodromyEntry` shows that its entries are continuous on
   `Aut (fiber t)`, from the continuity of the lisse monodromy
   (`lisseMonodromy_continuous_rep`).
2. `exists_trivialization_of_monodromyMatrices` (module
   `Langlands.AlgebraicGeometry.UniversalCoverMatrixTrivialization`) gives a
   lisse sheaf `H ≅ F` and a trivialization `ε` of its pullback to the
   universal cover whose transition matrix is the loop matrix of `R`.
3. In the section `Loop`: `continuous_integralEntry` shows that the integral
   entries `σ ↦ A σ i j` are continuous for the topology of `𝒪_E` as a
   subspace of `E ⊆ ℚ̄_ℓ`; `exists_loopEntries` takes `loopEntries`, once for
   `A` and once for `σ ↦ A σ⁻¹`. `transitionMatrix_fst_snd_apply` evaluates the transition
   matrix at a point `z` as `R (U.loop t z)` (`loopMatrix_apply`);
   `transitionMatrix_snd_fst_apply` evaluates the transition in the opposite
   order as `R (U.loop t z)⁻¹`, since after evaluation at `z` it is a left
   inverse of `R (U.loop t z)` (`transitionMatrix_snd_fst_mul`). The lemmas
   `transitionMatrix_fst_snd_eq_loopEntries` and
   `transitionMatrix_snd_fst_eq_loopEntries` rewrite these values as the
   images of the integral entries.
4. `exists_integralModel_of_integralTransitions` applied to `U.proj t` (weakly
   étale, quasi-compact and surjective by the universal cover API) and `ε`
   gives the lattice and the transition entries; `extendScalars_iso_of_iso`
   transports the identification of the scalar extension from `H` to `F`.
