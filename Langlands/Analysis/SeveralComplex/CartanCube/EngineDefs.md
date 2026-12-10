# Generators and syzygy statements near a set

Module `Langlands.Analysis.SeveralComplex.CartanCube.EngineDefs`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

For a sheaf of modules `F : CSheaf 𝒪` over a function sheaf on `X` and a set `K ⊆ X`, the two
statements proved on cubes by Cartan's method: Theorem A' (finite generation near `K`) and
Theorem B in its degree-one form (sections near `K` are combinations of any generating family).

## Definitions

- `InSpan F ν s K`: there are an open `W ≤ U` with `K ⊆ W` and coefficients `a : ι → 𝒪.sec W`
  with `s = ∑ᵢ aᵢ • νᵢ` over `W`; here `ν : ι → F.M U` and `s : F.M U`.
- `HasGens F K`: there are an open `U ⊇ K` and finitely many sections `ν : Fin m → F.M U` that
  generate `F` over `U` (`Generates F ν`).
- `HasSyz F K`: for every open `U ⊇ K`, every generating family `ν : Fin m → F.M U` and every
  section `s : F.M U`, `InSpan F ν s K`.

## Results

- `Generates.resT`: restrictions of a generating family generate.
- `HasGens.mono`, `InSpan.mono`: monotonicity in `K`.
- `HasSyz.inSpan`: `HasSyz F K` applies to generating families indexed by an arbitrary finite
  type.
- `HasSyz.tuple`: under `HasSyz F K`, for a generating family `ν : ι → F.M U` with `K ⊆ U` and
  finitely many sections `t : κ → F.M U`, there are an open `W ≤ U` with `K ⊆ W` and a matrix
  `A : Matrix ι κ (𝒪.sec W)` with `t = ν A` over `W`.

## Proofs

`HasSyz.inSpan` reindexes the family by `Fintype.equivFin` (`Generates.comp_equiv`) and
reindexes the coefficients back. `HasSyz.tuple` applies `HasSyz.inSpan` to each member of `t`,
intersects the finitely many neighbourhoods (`exists_opens_le_of_finite`) and restricts the
coefficients there.
