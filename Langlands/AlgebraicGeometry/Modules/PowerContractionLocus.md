# Nonvanishing loci of maps from tensor powers to the structure sheaf

Let `P` be a module sheaf on a scheme `X`, write `Pᵃ` for `tensorPow P a`, and let
`g : Pᵃ ⟶ 𝒪_X`. With `P = L⁻¹` for a line bundle `L`, such a `g` is a global section of `Lᵃ`,
and the open set defined here is the locus where that section does not vanish. On an open
`W` carrying a frame `e` of `P`, the coefficient `coeff g e = g(eᵃ)` (module
`PowerContraction`) is the local equation of `g`. This file attaches to `g` its nonvanishing
locus, proves that relative primality of local equations follows from a condition at points
of coheight one, and computes nonvanishing loci in a pencil `g₁ − r • g₀`. These are inputs to
a proof of Enriques–Severi–Zariski vanishing (`H¹(X, L⁻ᵐ) = 0` for `m ≫ 0`; Stacks Project,
Lemma 33.48.2, tag 0FD8), where the Koszul step (module `PowerContractionKoszul`) needs two
sections whose local equations are relatively prime. The formulation with frames and
morphisms to `𝒪_X` is internal to the Library. The mathematics is standard: on a scheme
whose local rings are factorial, two local equations have a common prime factor exactly when
they both vanish at a point of coheight one, and a closed subset of a Noetherian space has
finitely many irreducible components.

## Frames and coefficients

- `coeff_smul`: `coeff g (c • e) = cᵃ · coeff g e`.
- `coeff_sub_scalarHom`: for `r : Γ(X, ⊤)`, `coeff (g − scalarHom r g') e` is
  `coeff g e − r|_W · coeff g' e`.
- `exists_isUnit_smul_of_isFrameOn`: two frames `e`, `e'` on the same open differ by a unit,
  `e' = c • e`. Both maps `c ↦ c • e` and `c ↦ c • e'` are bijective (`isFrameOn_bijective`),
  so `e' = c • e` and `e = c' • e'`, and injectivity gives `c' c = 1`.
- `associated_germ_coeff`: for frames `e` on `W` and `e'` on `W'` and `x ∈ W ∩ W'`, the germs
  at `x` of `coeff g e` and `coeff g e'` are associated. Restrict both frames to `W ∩ W'`
  (`isFrameOn_res`, `coeff_res`); there they differ by a unit `c`, and the coefficients differ
  by the unit `cᵃ`.

## The nonvanishing locus

`nonvanishing g` is the union, over all opens `W` and all frames `e` of `P` on `W`, of the
basic opens `X.basicOpen (coeff g e)`.

`mem_nonvanishing_iff`: for a frame `e` of `P` on `W` and `x ∈ W`, the point `x` lies in
`nonvanishing g` if and only if the germ of `coeff g e` at `x` is a unit. If `x` lies in the
basic open of the coefficient on another frame `e'`, the two germs are associated
(`associated_germ_coeff`), so both are units.

## Pencils

Assume (`hP`) that every point of `X` lies in an open carrying a frame of `P`.

- `mem_nonvanishing_sub_of_not_mem`: if `y` lies in `nonvanishing g₁` but not in
  `nonvanishing g₀`, then `y` lies in `nonvanishing (g₁ − scalarHom r g₀)` for every `r`. In
  the local ring at `y` the germ of `g₀` lies in the maximal ideal and that of `g₁` does not,
  so their difference `g₁ − r g₀` does not lie in it either.
- `mem_nonvanishing_sub_of_specializes`: let `ζ ⤳ z`, with `ζ ∈ nonvanishing g₁`,
  `z ∉ nonvanishing g₁` and `z ∈ nonvanishing g₀`, and let `r` be zero or a unit. Then
  `ζ ∈ nonvanishing (g₁ − scalarHom r g₀)`. For `r = 0` this is the hypothesis on `ζ`. For a
  unit `r`, if `ζ` were outside the open set `nonvanishing (g₁ − r g₀)`, so would be its
  specialization `z`; then at `z` the germs of `g₁` and `g₁ − r g₀` lie in the maximal ideal,
  hence so does `r g₀`, contradicting that `r` and the germ of `g₀` at `z` are units.

## Relative primality

Assume `X` is integral.

- `germ_coeff_ne_zero`: if `nonvanishing h` is nonempty, every local coefficient of `h` has
  nonzero germs. A coefficient with zero germ at a point of `W` is zero on `W`
  (`germ_injective_of_isIntegral`), but `W` meets the nonempty open `nonvanishing h`
  because `X` is irreducible, and there the coefficient has unit germs.
- `isRelPrime_germ_coeff`: let `X` be in addition locally Noetherian with factorial stalks
  (`hUFD`), let `h : Pᵇ ⟶ 𝒪_X` have nonempty nonvanishing locus, and let `g : Pᵃ ⟶ 𝒪_X` be
  nonvanishing at every point `ζ` with `Order.coheight ζ = 1` outside `nonvanishing h`
  (`hgh`). Then for every frame `e` on `W` and `x ∈ W` the germs at `x` of `coeff g e` and
  `coeff h e` are relatively prime (`IsRelPrime`). Proof: the germ of `coeff h e` is nonzero,
  so in the factorial ring `𝒪_{X,x}` it suffices that no prime `π` divides both
  (`UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors`). A prime `π` of `𝒪_{X,x}`
  determines a point `ζ ⤳ x` of coheight one such that a section over a neighbourhood of `x`
  has non-unit germ at `ζ` exactly when `π` divides its germ at `x`
  (`Picard.PrimeDivisor.exists_primeGermPoint`). If `π` divided the germ of `coeff h e`, then
  `ζ ∉ nonvanishing h`, so `ζ ∈ nonvanishing g` by `hgh`, and `π` does not divide the germ
  of `coeff g e`.
- `finite_exceptional`: on a Noetherian integral scheme, if `nonvanishing h` is nonempty, the
  set of points `ζ` of coheight one outside `nonvanishing h` is finite. Write the closed
  complement of `nonvanishing h` as a finite union of irreducible closed subsets
  (`NoetherianSpace.exists_finset_irreducible`); a point `ζ` of the set lies in one of them,
  `k`, and is a specialization of the generic point `η` of `k`. If `ζ ≠ η`, then `ζ < η` in
  the specialization order, and `coheight ζ = 1` forces `η` to be maximal, that is, every
  generization of `η` is a specialization of `η`. The generic point of `X` is such a
  generization, so it would lie in the closed set `k` and outside `nonvanishing h`; but it
  lies in every nonempty open set. Hence `ζ = η`, and the set is contained in the finite set
  of generic points of the components.
