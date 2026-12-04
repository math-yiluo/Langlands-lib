# Singular cochains and their sheafification

This module defines the objects of the classical comparison between singular cohomology and
sheaf cohomology with constant coefficients, in modules over a commutative ring `R`, with
coefficients in an `R`-module `M`. Everything lives in one universe `u`: spaces are
`TopCat.{u}`, `R : Type u` and `M : ModuleCat.{u} R`.

## Singular cochains of a space

- `functions R M : (Type u)ᵒᵖ ⥤ ModuleCat R` sends a type `T` to the `R`-module of all functions
  `T → M` (pointwise operations) and a function `f` to precomposition with `f`.
- `cosimplicial R M : TopCat.{u}ᵒᵖ ⥤ CosimplicialObject (ModuleCat R)` sends a space `Y` to the
  cosimplicial module whose degree-`n` term is the module of all functions from the singular
  `n`-simplices of `Y` (Mathlib's `TopCat.toSSet`, i.e. continuous maps from the standard
  topological `n`-simplex) to `M`. Its coface maps are precomposition with the face maps of
  the singular simplicial set.
- `complexFunctor R M` is `cosimplicial R M` followed by Mathlib's alternating coface complex,
  and `complex R M Y` is its value at `Y`. In degree `n` it is the module of `M`-valued
  singular `n`-cochains, and its differential is
  `(dφ)(σ) = ∑ᵢ (-1)ⁱ φ(σ ∘ δⁱ)`, the alternating sum over the faces of `σ`.
  A function from simplices to `M` is the same as an `R`-linear map from the free `R`-module
  on the simplices to `M`. So this is the usual singular cochain complex `Hom_R(C_•(Y; R), M)`,
  written with functions.
- `constantsIn R M Y n` is the map from `M` to the `n`-cochains sending `m` to the constant
  function `m`. `constantsIn_comp_δ` says that it commutes with every coface map, and
  `constants_d` that the constant `0`-cochains are cocycles: the two faces of a `1`-simplex
  give `m - m = 0`.
- `spaceAugmentation R M Y : M[0] ⟶ complex R M Y` is the resulting map from `M` in degree
  zero.

## Presheaves and sheaves of singular cochains on a space `X`

- `presheafComplex R M X` is the cochain complex of presheaves of `R`-modules on `X` obtained by
  applying the Library's `ExactColimit.functorComplex` (a functor to complexes viewed as a complex
  of functors, degreewise and pointwise) to `U ↦ complex R M U`, where an open set `U` is a space
  via Mathlib's `Opens.toTopCat`. Evaluating it at `U` gives back `complex R M U`. Its restriction maps restrict singular simplices. It is the
  presheaf `S` of Petersen, §1.4.
- `sheafComplex R M X` applies Mathlib's sheafification `presheafToSheaf` degreewise. Its terms
  are the sheafified singular cochains.
- `presheafConstants R M X` maps the constant presheaf of `M` to the presheaf of `0`-cochains by
  the constant functions, and `presheafConstants_d` says that it composes to zero with the
  differential. `augmentation R M X` is the corresponding map from the constant sheaf of `M`
  (Mathlib's `constantSheaf`, the sheafification of the constant presheaf) in degree zero to
  `sheafComplex R M X`. It is the sheafified unit `A → S` of Petersen, §1.4 (i)–(ii).
- `globalComparison R M X` maps the singular cochain complex of `X`, viewed as the open
  subspace `⊤`, to the complex of global sections of `sheafComplex R M X`. Global sections are
  the functor `Sheaf.CompactSupport.globalSections` (evaluation at `⊤`), the functor whose
  right derived functors are `TopologicalDerivedSections.ordinaryCohomology`. In each degree
  the map is the canonical map `toSheafify` of a presheaf to its sheafification, evaluated at
  `⊤`; it commutes with the differentials by naturality of `toSheafify`. It is the map
  `Γ(X, S) → Γ(X, S⁺)` of Petersen, §1.4 (iv).

## Source

Dan Petersen, *A remark on singular cohomology and sheaf cohomology*, arXiv:2102.06927v3,
§1.4 (PDF p. 1): the cochain complex of presheaves `U ↦ C^k_sing(U, A)`, its sheafification,
the unit from the constant presheaf, and the map on global sections. Petersen works with an
abelian group `A`. Here the coefficients are an `R`-module, and all maps are `R`-linear because
they are given by restriction of simplices and by integer combinations of face maps.
