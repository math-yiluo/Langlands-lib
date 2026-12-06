# The generic monodromy at `∞'` of a Fourier transform is its nearby stalk

Module `Langlands.Correspondence.Laumon.InfiniteFourierTargetMonodromy`. It proves the
statement `InfiniteFourierTargetMonodromyStatement` of the module
`LocalFourierGlobalMonodromyInputs` (theorem `infiniteFourierTargetMonodromy`).

## The statement

Let `k` be a finite field, `ℓ` a prime different from its characteristic,
`ψ : k → ℚ̄_ℓ` an additive character, `K` a bounded constructible complex on the affine
line and `n` an integer. Let `W` be the generic monodromy at `∞'` of the Fourier
transform `FTψ(K)`: the stalk of `𝓗ⁿ(FTψ K)` pulled back to the punctured henselian trait
at `∞'`, as a representation of `Gal(endGenericClosure k / endField k)`
(`fieldMonodromyRepresentation` of `infinityEndLisseSheaf`). Then there is a `ℚ̄_ℓ`-linear
isomorphism `θ` from `W` to the `n`-th cohomology of the stalk at the closed point of the
nearby cycles, on the identity chart of the henselian trait at `∞'`, of the restriction
to that trait of the compactified Fourier transform (`infiniteFourierTargetComplex`;
`pointStalkCohomology` of `infiniteFourierTargetNearbyCycles`). The affine transform
`FTψ(K)` itself is not defined on the whole trait: the coordinate `x′` of the affine line
pulls back to `t⁻¹` on the punctured trait and has a pole at the closed point. It enters
only through `W`, on the punctured trait. The isomorphism `θ`
carries the action of `σ` on `W` to the arithmetic action
`Hⁿ(rationalPointStalkAction … σ)` on the stalk (`IsLocalFourierStalkIdentification`).
This is the identification of the generic monodromy with the nearby cycles at the closed
point of a henselian trait, SGA 7 XIII (2.1.4), used in Laumon 1987, (2.3.3.1), printed
p. 161.

## The proof

Let `H = InfiniteFourierGenericSections ℓ ψ K n` be the group of morphisms
`Lπ^*(Λ[-n]) ⟶ Lε^* B^nr` on the geometric generic fibre of the identity chart, where `B`
is the restriction of the compactified transform to the trait
(`infiniteFourierTargetComplex`). Both sides are identified with `H`:

- `infiniteFourierGenericMonodromyHom : H → W` is the composite of
  `genericToStrictGenericHom` (to morphisms on the strict generic point `Spec Ω_s`),
  `strictGenericToFourierHom` (to morphisms `Lπ^*(Λ[-n]) ⟶ Lγ^* FTψ(K)`) and
  `infiniteFourierMonodromyHom` (module `InfiniteFourierFieldSectionsHom`).
- `infiniteFourierGenericStalkHom : H → stalk` is the composite of
  `genericToNearbyStalkHom` (module `TraitNearbySectionsHom`) and the inverse of
  `pointSectionsHomEquiv` (module `PointStalkHom`).

On `H` there are two operations. `infiniteFourierGenericSmul c` is precomposition with
the multiplication by `c ∈ ℚ̄_ℓ` on `Lπ^*(Λ[-n])`. `infiniteFourierGenericAction σ`
restricts along the automorphism `g_σ` of the geometric generic fibre and then applies
the transport `traitNearbyGenericTransport`. Both maps out of `H` are

- bijective (`bijective_infiniteFourierGenericMonodromyHom`,
  `bijective_infiniteFourierGenericStalkHom`), as composites of bijections;
- additive (`…_add`), by the additivity of each step (module
  `InfiniteFourierGenericSectionsLinear` and `infiniteFourierMonodromyHom_add`);
- compatible with scalars (`…_smul`): `infiniteFourierGenericSmul c` goes to the
  multiplication by `c`. Here `genericToStrictGenericHom_precomp`,
  `strictGenericToFourierHom_precomp` and `infiniteFourierMonodromyHom_smul` are used on
  one side, and `genericToNearbyStalkHom_precomp` and `pointSectionsHomEquiv_symm_precomp`
  on the other. The `ℚ̄_ℓ`-structure of the stalk is the restriction of scalars along
  the constant sections (`localFourierStalkScalars`);
- equivariant (`…_action`): `infiniteFourierGenericAction σ` goes to the monodromy
  action of `σ` on `W` (`genericToStrictGenericHom_action`,
  `strictGenericToFourierHom_action`, `infiniteFourierMonodromyHom_fieldMonodromy`), and
  to the stalk action on the cohomology of the nearby cycles
  (`pointSectionsHomEquiv_symm_genericToNearbyStalkHom_action`, specialized to the closed
  point `finiteFourierTargetPoint k` with `τ = strictResidueGalois σ`).

The abstract lemma `linearEquivOfBijectivePair` turns two bijections `Ψ : H → V`,
`Φ : H → N` with these additivity and scalar properties into the linear equivalence
`Φ ∘ Ψ⁻¹ : V ≃ₗ N`. `linearEquivOfBijectivePair_intertwine` shows that it intertwines
maps on `V` and `N` corresponding to a common map on `H`. Applied to the two maps above,
this gives `infiniteFourierTargetMonodromyEquiv` and its equivariance
`isLocalFourierStalkIdentification_infiniteFourierTargetMonodromyEquiv`, hence the
theorem.

Each property of the composite maps is proved for the explicit composite by a chain of
equalities. The chain is matched with the statement for the named maps with
`exact_opaque` (module `Langlands.Tactic.ExactOpaque`), which lets the kernel check the
conversion with the composition and comparison isomorphisms and the named steps kept
opaque.

## References

- P. Deligne, N. Katz (eds.), *Groupes de monodromie en géométrie algébrique* (SGA 7 II),
  Lecture Notes in Math. 340, Springer, 1973, exposé XIII, (2.1.4).
- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
  conjecture de Weil*, Publ. Math. IHÉS 65 (1987), 131–210, (2.3.3.1).
