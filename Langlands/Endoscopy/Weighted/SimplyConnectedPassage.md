# The passage to the simply connected cover for the actual Levi heights

Module `Langlands.Endoscopy.Weighted.SimplyConnectedPassage`.

## Main result

`simplyConnectedPassage` proves `SimplyConnectedPassageStatement`
(module `Langlands.Endoscopy.Weighted.SimplyConnectedLevi`; J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.4, p. 147) from two group-theoretic
statements of the module `Langlands.Endoscopy.Weighted.CoverRoots`:

```
theorem simplyConnectedPassage (hF1 : CoverRestrictedRootStatement)
    (hF2 : CoverSubtorusSpaceStatement) : SimplyConnectedPassageStatement
```

- `CoverRestrictedRootStatement`: a nonzero character `ψ` of the split central torus
  `A_{R_sc}` of the cover's Levi subgroup is the pull-back through `τ` of a relative root
  of `A₀` that vanishes on the face cocharacter `FLv.ν` exactly when it is the restriction
  of a relative root of the cover's torus `A₀s`.
- `CoverSubtorusSpaceStatement`: the vectors of `𝔞_R` orthogonal to the central space of
  `R` lie in the real span of the cocharacters `τ ∘ ν` of `A_{R_sc}`.

This file does not prove these two statements; it proves the target statement from them.
The final step applies `IsRestrictedRootComparison.twistedWeight_eq` (module
`Langlands.Endoscopy.Weighted.IsometricWeight`) to a linear isometry
`ι : 𝔞_{R_sc} → 𝔞_R` built below, so the two twisted weights are compared directly
through `ι`, without using positivity of the weight families.

## The steps of the proof

Write `𝔞_{R_sc} = CA.Rrs.subtorusSpace CA.Vs.f` and `𝔞_R = Rr.subtorusSpace V.f`.

1. **Regular lattice points** (`exists_regular_apply`). If `as` is the real span of the
   image of an additive map `u : X →+ Es`, every chamber of `Rs` in `as` contains a regular
   point `u ν`. Proof: write a regular `y` as a finite real combination of the `u k`. The
   finitely many nonzero restricted roots have nonzero, hence strictly signed, pairings
   with `y`; these conditions are open in the coefficients, so a rational coefficient
   vector satisfies them (density of `ℚ` in `ℝ`, through `DenseRange.piMap`), and
   multiplying by a common denominator (`exists_nat_mul_rat_eq_int`) gives an integral
   combination `ν` with the same sign pattern. Then `u ν` is regular in the same chamber.

2. **The isometry from the Gram identity** (section `Gram`, `CoverArrangement.isometry`).
   For families `u : X → Es` and `v : X → E` with equal Gram matrices, the linear map
   `u ν ↦ v ν` is well defined on the span of the `u ν` (the kernel of the combination map
   of `u` lies in that of `v`) and preserves inner products, so it gives a linear isometry
   `gramIsometry` into any subspace containing the `v ν`. Applied with
   `u ν = CA.Rrs.vector (ν ≫ CA.Vs.f)` (`coverVector`) and
   `v ν = Rr.vector (ν ≫ CA.τ ≫ V.f)` (`baseVector`), whose Gram matrices agree by the
   field `CA.inner_eq`, it gives `CoverArrangement.isometry : 𝔞_{R_sc} →ₗᵢ[ℝ] 𝔞_R`,
   sending the vector of a cocharacter `ν` to the vector of `τ ∘ ν`
   (`isometry_apply_vector`). The image of `ι` is the span of the `baseVector`s,
   `Rr.subtorusSpace (CA.τ ≫ V.f)` (`exists_gramIsometry_eq`).

3. **Roots and characters** (section `Realization`). A root with nonzero restriction to a
   subtorus space comes from a relative root
   (`RootRealization.exists_relativeRoot_of_restrictedRoot_ne_zero`): roots in the pad
   are orthogonal to the realized space. Conversely every character of `A₀` is
   represented through the pairing by a vector of the realized space, by the Riesz
   representation of the linear form `1 ⊗ ν ↦ ⟨χ, ν⟩` on `ℝ ⊗ X_*(A₀)`
   (`exists_inner_eq_latticePairing`), so every relative root is realized by a root
   (`exists_mem_of_relativeRoot`). If `α` and `β` realize characters `χ` and `χs` with
   `τ ≫ V.f ≫ χ = CA.Vs.f ≫ χs`, then `⟪α, ι y⟫ = ⟪β, y⟫` for all `y`
   (`inner_isometry`), and `restrictedRoot_eq_of_inner` turns this into
   `restrictedRoot 𝔞_R α = ι (restrictedRoot 𝔞_{R_sc} β)` once the left side is known to
   lie in the image of `ι`.

4. **The restricted roots correspond** (`isRestrictedRootComparison`). By
   `CoverSubtorusSpaceStatement`, together with `centralSpace_le_of_isLeviSpace` and
   `restrictedRoot_mem_orthogonal_centralSpace`, every restricted root of `R` on `𝔞_R`
   lies in the image of `ι` (`exists_isometry_eq_restrictedRoot`). For `α` a root of the
   Levi `leviRoots R Q` with nonzero restriction, the relative root `χ` it realizes
   vanishes on `FLv.ν` (since `α` and `-α` are both outside `posSet R` at the face vector)
   and `τ ≫ V.f ≫ χ ≠ 0`; `CoverRestrictedRootStatement` gives a relative root `χs` of the
   cover with the same pull-back, and the root `β` realizing it satisfies the required
   equation. The backward direction runs the same argument in reverse, the vanishing on
   `FLv.ν` placing the root `α` in `leviRoots R Q`. This is
   `IsRestrictedRootComparison ι CA.Rs (leviRoots R Q)`.

5. **The Levi heights correspond** (`leviHeight_isometry`). For `r ∈ R_sc(F)`, the height
   of its image in `R(F)` is `ι` of its height. Both heights are determined by their
   pairings with the fixed characters (`separates`). The pairing of a character `χ` with
   `ι x` equals the pairing of its restriction `characterRestrict CL.πR χ` with `x`: by
   `linearMap_ext_of_span` it suffices to check this on the `coverVector`s, where both
   sides are lattice pairings (`RealizesPairing` from `FL.IsActual` and `CA.IsActual`)
   that agree by `CA.compat` (`latticePairing_restrictCharacter`). The evaluations then
   agree by `localHeight_characterRestrict`.

6. **The heights correspond on the chambers** (`height_isometry`). For a regular
   `y ∈ 𝔞_{R_sc}` and `l ∈ L_sc(F)`, choose by step 1 a cocharacter `ν` with `u ν` regular
   in the chamber of `y`; by the root comparison, `ι y` and `ι (u ν)`, the vector of
   `τ ∘ ν`, lie in the same chamber of `leviRoots R Q`, and that chamber is regular. Factor
   `l = m u k` by `sc.factor`. The unipotent part `u` lies in the unipotent radical of the
   cocharacter `ν` of `L_sc` (`RealizesUnipotent` from `CA.IsActual`), its image lies in
   that of `τ ∘ ν` (`Dynamic.unipotent_le_comap` and `groupHom_comp_πL`), which is
   `FL.levi.N` of the chamber by `FL.IsActual`; the compact part maps into `UL.K` by the
   hypothesis on `Us.K`; and the Levi embeddings commute with the cover maps (`CL.commR`).
   Then `height_eq` on both sides and step 5 give
   `FL.levi.height (πL l) (posSet (leviRoots R Q) (ι y)) = ι (sc.height l (posSet CA.Rs y))`.

7. **Conclusion** (`simplyConnectedPassage`). Steps 4 and 6 are the hypotheses of
   `IsRestrictedRootComparison.twistedWeight_eq`, which gives the equality of the twisted
   weights of `L_Q` and of `L_sc`.
