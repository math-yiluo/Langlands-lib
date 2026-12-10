# Sheaves of modules over a sheaf of complex functions

Module `Langlands.Analysis.SeveralComplex.CartanCube.HolSheaf`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

A concrete theory of sheaves of modules over a sheaf of complex-valued functions on a topological
space `X`, sufficient for Cartan's theory of coherent sheaves on cubes. It is independent of
Mathlib's sheaf API; the modules `Transport` and `TransportCoherent` connect it to Mathlib's
`SheafOfModules`.

## Definitions

- `restrictFun h f`: restriction of `f : U → ℂ` to an open `V ≤ U`.
- `HolStructure X`: for every open `U` a subalgebra `sec U` of the functions `U → ℂ`, stable
  under restriction (`res_mem`) and local (`mem_of_local`: a function which near every point
  restricts into the subalgebra belongs to it). `resAlg h : sec U →ₐ[ℂ] sec V` is restriction,
  with `resAlg_apply`, `resAlg_refl`, `resAlg_self`, `resAlg_resAlg`; `ext_of_local` (functions
  agreeing near every point agree) and `exists_glue` (functions on the members of a cover that
  agree on overlaps glue).
- `CSheaf 𝒪`: a sheaf of `𝒪`-modules, given by the modules of sections `M U` (an
  `AddCommGroup` and a `𝒪.sec U`-module), additive restriction maps `res` compatible with the
  scalar action (`res_smul`) and functorial (`res_self`, `res_res`), and the sheaf axioms
  `eq_zero_of_local` (a section vanishing near every point vanishes) and `glue` (compatible
  sections over the members of a cover indexed by a type glue). Derived lemmas include
  `ext_of_local` and `exists_glue₂` (gluing over two open sets).
- `free 𝒪 m`: the free sheaf `𝒪^m` with sections `Fin m → 𝒪.sec U`, and `free.basis` its
  standard basis.
- `Generates F ν`: sections `ν : Fin m → F.M U` generate `F` over `U`, i.e. every section over an
  open `V ≤ U` is, near every point of `V`, a linear combination of the restrictions of the `νᵢ`.
- `LocFinGen F Y`: every point of `Y` has an open neighbourhood `U ≤ Y` with finitely many
  generating sections over `U`.
- `relSub F ν V`: the submodule of `(𝒪.sec V)^m` of tuples `a` with `∑ aᵢ νᵢ = 0` on every open
  subset of `V ∩ U` (`mem_relSub_iff`), stable under restriction (`relSub_res`) and local
  (`relSub_local`).
- `CSheaf.sub G P hres hloc`: the subsheaf of `G` given by submodules of sections stable under
  restriction and determined locally, with the inclusion `CSheaf.subVal` (injective) and
  `CSheaf.subMk`; `CSheaf.sub_congr` identifies subsheaves defined by equal submodules.
- `rel F ν`: the sheaf of relations of `ν`, the subsheaf of `free 𝒪 m` given by `relSub F ν`,
  with `relVal`, `relMk` and `relVal_res_apply`; `relSub_sub`, `rel_sub`: relations among
  sections of a subsheaf are those of their images in the ambient sheaf.
- `CSheaf.Hom G F`: `𝒪.sec V`-linear maps `app V` on sections commuting with restriction, and
  `CSheaf.ker p`, the kernel subsheaf (`CSheaf.ker_res`, `CSheaf.ker_loc`).
- `Coherent F Y`: `LocFinGen F Y`, and for every open `U ≤ Y` and all finitely many sections
  `ν` of `F` over `U`, `LocFinGen (rel F ν) U`.

## Proofs

The lemmas are direct consequences of the axioms. The sheaf axioms of `rel F ν` and of
`CSheaf.sub` are inherited from the ambient sheaf because the defining submodules are stable
under restriction and local; those of `free 𝒪 m` come from the locality of `𝒪`
(`HolStructure.ext_of_local`, `HolStructure.exists_glue`).
