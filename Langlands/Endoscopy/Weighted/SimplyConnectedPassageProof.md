# The passage to the simply connected cover for the actual Levi heights: proof

Module `Langlands.Endoscopy.Weighted.SimplyConnectedPassageProof`.

## Main result

```
theorem simplyConnectedPassageProof : SimplyConnectedPassageStatement
```

`SimplyConnectedPassageStatement` (module `Langlands.Endoscopy.Weighted.SimplyConnectedLevi`;
J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4, p. 147):
for an actual centralizer arrangement of the Levi subgroup `R` of `D`, a face Levi `L_Q ⊇ R`,
the preimages `L_sc ⊇ R_sc` in the simply connected cover `D_sc → D_der → D` with a Euclidean
realization, a unit of `L_sc` whose subgroup is the preimage of that of `L_Q`, and actual
heights on `L_sc`, the weight `v^{L_Q}_R` of the image of every `l ∈ L_sc(F)` in `L_Q(F)`
equals the weight `v^{L_sc}_{R_sc}(l)`.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## The proof

The proof is the term

```
simplyConnectedPassage coverRestrictedRoot
  (coverSubtorusSpace_of_coverDerivedCocharacter coverDerivedCocharacter)
```

which assembles four results, all at the universe levels `u, v, w, w'` of the target:

1. `simplyConnectedPassage` (module `Langlands.Endoscopy.Weighted.SimplyConnectedPassage`)
   derives `SimplyConnectedPassageStatement` from the two statements of the module
   `Langlands.Endoscopy.Weighted.CoverRoots`, `CoverRestrictedRootStatement` (F1) and
   `CoverSubtorusSpaceStatement` (F2). It builds a linear isometry `𝔞_{R_sc} → 𝔞_R`
   from the Gram identity `CA.inner_eq`, shows with F1 and F2 that it matches the restricted
   roots of `L_Q` on `𝔞_R` with those of `L_sc` on `𝔞_{R_sc}` and the Levi heights on the
   chambers, and concludes by `IsRestrictedRootComparison.twistedWeight_eq` (module
   `Langlands.Endoscopy.Weighted.IsometricWeight`).
2. F1 is `coverRestrictedRoot` (module `Langlands.Endoscopy.Weighted.CoverRestrictedRootProof`):
   a nonzero character `ψ` of `A_{R_sc}` is the pull-back `χ ∘ τ` of a relative root `χ` of
   `A₀` vanishing on the face cocharacter exactly when it is the restriction of a relative
   root of the cover's torus `A₀s`.
3. F2 is `coverSubtorusSpace_of_coverDerivedCocharacter coverDerivedCocharacter`:
   - `coverSubtorusSpace_of_coverDerivedCocharacter` (module
     `Langlands.Endoscopy.Weighted.CoverSubtorusSpace`) proves that
     `CoverDerivedCocharacterStatement` (F2b) implies F2. Every vector of `𝔞_R` orthogonal to
     `𝔞_D` lies in the real span of the vectors of the cocharacters of `A_R` with values in the
     derived group of `D` (Weyl differences `ν - w·ν` lie in the derived group, and the inner
     product is Weyl invariant), and by F2b each such cocharacter is, up to a positive
     multiple, `τ` of a cocharacter of `A_{R_sc}`.
   - `coverDerivedCocharacter` (module
     `Langlands.Endoscopy.Weighted.CoverDerivedCocharacterProof`) proves F2b: a positive
     multiple of a cocharacter of `D_der` lifts through the central isogeny `D_sc → D_der`
     into `R_sc`, and pairing the characters of `R_sc` with the lift defines, up to a positive
     multiple, a cocharacter of `A_{R_sc}` whose image under `τ` is a multiple of the given
     cocharacter of `A_R`.
