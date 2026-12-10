# Coherence of transported sheaves of modules

Module `Langlands.Analysis.SeveralComplex.CartanCube.TransportCoherent`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

For a holomorphic chart `c : HolChart P σ` and a sheaf of modules `M` over `holR P`, the
transported sheaf `c.T M` (module `Transport`) is coherent over the chart domain `c.Y`, in the
sense of `Coherent` (module `HolSheaf`), whenever `M` is coherent in the sense of Mathlib's and
the Library's `SheafOfModules.IsCoherent`.

## Results

- `freeCoord_sum_restrict`, `coordsOver_sum_restrict`: a linear relation
  `∑ dₖ • gₖ|_A = w|_A` among restrictions of arbitrary sections `gₖ`, `w` of a sheaf of modules
  `K`, with coefficients `dₖ` in the ring of the common restriction object `A`, is carried
  through a morphism `K ⟶ free ι'` to a finite free sheaf and gives, after taking coordinates,
  the same relation `∑ dₖ · (coordinate of gₖ)|_A = (coordinate of w)|_A` (on a general site,
  and over a slice `Over U₀` of the open sets of a space, with coordinates read in the original
  sheaf of rings).
- `generates_T`: if `s : Fin n → M.val.obj (op W₀)` generate `M` locally
  (`Stacks.SheafOfModules.GeneratesLocally`), then for every open `U ≤ c.Y` with `c.Φ U ≤ W₀`
  the restrictions of the `sᵢ` to `c.Φ U` generate `c.T M` over `U`.
- `locFinGen_T`: if `M` is of finite type, `LocFinGen (c.T M) c.Y`.
- `mem_relSub_T_iff`: for `V ≤ U` and `ν : Fin m → (c.T M).M U`, a family `a` of holomorphic
  functions on `V` is a relation of `ν` exactly when `∑ᵢ c.ρR V (aᵢ) • νᵢ = 0` over `c.Φ V`.
- `locFinGen_rel_T`: if `M` is coherent, then for every open `U ≤ c.Y` and
  `ν : Fin m → (c.T M).M U`, `LocFinGen (rel (c.T M) ν) U`.
- `coherent_T`: if `M` is coherent, then `Coherent (c.T M) c.Y`.

## Proofs

- `generates_T`: a section `t` over `c.Φ V` is, on a cover, a combination of the `sᵢ` with
  holomorphic coefficients on the complex points; near `c.toFun x` take the member `W` of the
  cover, pass to `V ⊓ c.Ψ W`, and transport the coefficients back to `ℂ^σ` with `c.ρInv`, using
  `c.ρ_ρInv`.
- `locFinGen_T`: a sheaf of finite type has local generators on a cover of the complex points
  (`Stacks.SheafOfModules.isFiniteTypeSections_of_isFiniteType`); `generates_T` transports them
  to the open sets `c.Ψ (U i)`.
- `locFinGen_rel_T`: the family `ν` defines a morphism `freeToOver` from the free sheaf of rank
  `m` over `c.Φ U` to `M` restricted to `c.Φ U`. Its kernel is of finite type because `M` is
  coherent (`SheafOfModules.IsCoherent.kernel_isFiniteType`), so it has local generators on a
  cover. The sections of the kernel are exactly the relations of `ν` (by
  `coordsOver_sum_restrict` and `mem_relSub_T_iff`), and the coordinates of the local generators
  of the kernel, transported back by `c.ρInv`, generate the relation sheaf `rel (c.T M) ν` near
  every point of `U`.
- `coherent_T` combines `locFinGen_T` (a coherent sheaf is of finite type) and
  `locFinGen_rel_T`.
