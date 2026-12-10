# Finite families of sections and matrices of functions

Module `Langlands.Analysis.SeveralComplex.CartanCube.Tuples`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

For a sheaf of modules `F : CSheaf 𝒪` (module `HolSheaf`), a family `ν : ι → F.M U` and a matrix
`D : Matrix ι κ (𝒪.sec U)`, `F.tupMul ν D : κ → F.M U` is the family with members
`∑ᵢ Dᵢₖ • νᵢ` (row vector times matrix). The gluing of generators over cubes manipulates
generating families through such transition matrices.

## Results

- `exists_opens_le_of_finite`: finitely many open sets containing a set `K` contain a common open
  set containing `K` (their intersection).
- `F.resT h ν`: restriction of a family (`resT_apply`, `resT_resT`, `resT_self`).
- `F.tupMul ν D` with `tupMul_apply`, `tupMul_mul` (`(ν D) D' = ν (D D')`), `tupMul_one`,
  `resT_tupMul` (restriction commutes with `tupMul`, the matrix being restricted entrywise),
  `tupMul_add`, `tupMul_sub`, `tupMul_add_left`, `tupMul_zero_left`, and
  `tupMul_sumElim_fromBlocks`: `(a ⊔ b) [[P, Q], [R, S]] = (a P + b R) ⊔ (a Q + b S)` for
  `Sum.elim` families and block matrices.
- `exists_glueT₂`: families over `U'` and `U''` that agree on `U' ⊓ U''` glue to a family over
  `U' ⊔ U''`.
- `Generates.of_comb`: if `ν` generates and `ν = τ D` for some matrix `D`, then `τ` generates.
- `Generates.comp_equiv`: generation is invariant under reindexing by an equivalence.
- `Generates.of_local`: a family over `U` generates if near every point of `U` its restriction
  generates.
- `Generates.of_sup`: a family over `U' ⊔ U''` generates if its restrictions to `U'` and to `U''`
  generate.

## Proofs

The algebraic identities are finite-sum manipulations using `res_smul`, `res_res` and the
additivity of restriction. `exists_glueT₂` glues each member with `CSheaf.exists_glue₂`.
`Generates.of_comb` substitutes `ν = τ D` into the local combinations given by `ν`;
`Generates.of_local` and `Generates.of_sup` restrict a section to a neighbourhood where the
restricted family generates and use `res_res`.
