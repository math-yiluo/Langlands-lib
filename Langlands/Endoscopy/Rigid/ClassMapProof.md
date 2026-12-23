# Kaletha, Proposition 3.2: the class map `ξ* : Hom(u, Z)^Γ → H²(Γ, Z)`

Module `Langlands.Endoscopy.Rigid.ClassMapProof`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
Proposition 3.2 (printed p. 572): for a finite multiplicative group `Z` over a local field `F`
of characteristic `0`, the map `ξ* : Hom(u, Z)^Γ → H²(Γ, Z)` is surjective, and it is also
injective when `Z` is split.

## Declarations

- `isTwoCoboundary_of_forall_hasInvariant hinv hA hd h`: the coboundary criterion over a local
  field. Let `inv` be a local invariant and `A` a finite Galois module with locally constant
  action. A `2`-cocycle `d : Γ → Γ → A` is a coboundary once its push-forward along every
  Galois-equivariant character `A → Kˣ` has invariant `0`.
- `classMapStatement : ClassMapStatement`: the proof of the Library statement
  `Langlands.Endoscopy.Rigid.ClassMapStatement` of `Langlands.Endoscopy.Rigid.GerbeStatement`.

## Proofs

`isTwoCoboundary_of_forall_hasInvariant` splits into the two cases of `IsLocalInvariant`:

- Nonarchimedean `F` of characteristic `0`: here `inv` is `GaloisCohomology.Local.invariant`.
  The action on `A` is locally constant, so `A` is a smooth representation
  (`isSmoothRep_mulRep_of_isLocallyConstant`). The criterion is then
  `isTwoCoboundary_iff_forall_hasInvariant` of `Langlands.Endoscopy.Rigid.LevelNonarchimedean`,
  which comes from local Tate duality.
- `F ≅ ℝ` or `F ≅ ℂ`: the criterion is `isTwoCoboundary_iff_forall_hasInvariant_of_archimedean`
  of `Langlands.Endoscopy.Rigid.LevelArchimedean`.

Both criteria state the character condition as `χ(σ a) = σ • χ(a)`. This is the same as the
`Units.map σ` form used here: the two agree by definition.

`classMapStatement` introduces the data of `ClassMapStatement` and has two parts:

- Surjectivity: `classMap_surjective` of `Langlands.Endoscopy.Rigid.ClassMap.Surjective`, with
  its coboundary-criterion hypothesis discharged by `isTwoCoboundary_of_forall_hasInvariant`.
- Injectivity for split `Z`: `classMap_injective` of
  `Langlands.Endoscopy.Rigid.ClassMap.Injective`.
