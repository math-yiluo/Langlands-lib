# Transport of sheaves of modules along a holomorphic chart

Module `Langlands.Analysis.SeveralComplex.CartanCube.Transport`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

For a complex scheme `P : Over (Spec ℂ)`, `holR P` is the sheaf of scalar holomorphic functions
`complexHolomorphicRings P`, typed as a sheaf of rings on the open sets of `complexPoints P`. For a
holomorphic chart `c : HolChart P σ` (module `HolChart`) and a sheaf of modules
`M : SheafOfModules (holR P)` (Mathlib's `SheafOfModules`), the transported sheaf `c.T M` is a
sheaf of modules over `stdHol (σ → ℂ)` in the sense of module `HolSheaf`.

## Definitions

- `c.ρR V`: the algebra map `c.ρ V` as a ring homomorphism into the sections of `holR P` over
  `c.Φ V` (`ρR_apply`).
- `c.TM M V`: the sections of `M` over `c.Φ V`, a module over `(stdHol (σ → ℂ)).sec V` through
  `c.ρR V` (`smul_def`); `abSheaf M`, the underlying sheaf of abelian groups; `c.resT M h`, the
  restriction maps (`resT_apply`).
- `c.T M : CSheaf (stdHol (σ → ℂ))`, with sections `(c.T M).M V = M.val.obj (op (c.Φ V))`
  (`T_M`) and restriction along `c.Φ V' ≤ c.Φ V` (`T_res_apply`).
- `c.homT p : (c.T M).Hom (c.T N)` for `p : M ⟶ N`, acting on sections over `V` as
  `p.val.app (op (c.Φ V))` (`homT_app`).

## Results

- `locSurj_homT`: if `p : M ⟶ N` is an epimorphism of sheaves of modules, then `c.homT p` is
  locally surjective over the chart domain `c.Y` (`LocSurj`, module `LiftStep`).

## Proofs

The module axioms and the compatibility of restriction with scalars come from the presheaf of
modules `M.val`. The sheaf axioms of `c.T M` (`eq_zero_of_local`, `glue`) follow from the sheaf
condition of the underlying sheaf of abelian groups `abSheaf M`, because `c.Φ` preserves the
covers in question (`Φ_inf_le`, `Φ_mono`). For `locSurj_homT`, Mathlib's sheaf-theoretic
epimorphisms are locally surjective
(`Stacks.SheafOfModules.EpiMono.exists_covering_of_epi`): a section `f` of `N` over `c.Φ V`
lifts on an open `W` of complex points containing `c.toFun x`; the open set `V ⊓ c.Ψ W` contains
`x`, and its image `c.Φ (V ⊓ c.Ψ W) ≤ W` (`Φ_inf_Ψ_le`) carries the restricted lift.
