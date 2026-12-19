# The restricted roots of the simply connected cover of a Levi subgroup

This module proves `Langlands.Endoscopy.Weighted.CoverRestrictedRootStatement`,
stated in `Langlands.Endoscopy.Weighted.CoverRoots`, as the theorem

`Langlands.Endoscopy.Weighted.coverRestrictedRoot : CoverRestrictedRootStatement.{u, v, w, w'}`.

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, pp. 144–146, where the groups \(L_{sc}\supseteq
R_{sc}\) in the simply connected cover are compared with \(L_Q\supseteq R\) in
\(D\). The Lean proof below follows the reasoning recorded in the docstring of
the statement: both sides are nonzero weights of
\(A_{R_{sc}}\) on Lie algebras, and the maps between the Lie algebras identify
the nonzero weight spaces.

## The statement

The data are a face Levi subgroup `FLv : FaceLevi Rr V Q` of the connected
centralizer \(D\) = `P.D` (the centralizer \(L_Q\) = `FLv.group` of the
cocharacter `FLv.ν ≫ V.f` of \(A_R\), with `FLv.incl : L_Q ⟶ D`), a
`CL : CoverLevi FLv` (the derived group `CL.d : D_der ⟶ D`, its simply connected
cover `CL.π : D_sc ⟶ D_der`, and the preimage \(L_{sc}\) = `CL.levi` of \(L_Q\)
with `CL.incl : L_sc ⟶ D_sc` and `CL.πL : L_sc ⟶ L_Q`), and a
`CA : CoverArrangement CL` (a split torus `CA.i₀s : A₀s ⟶ L_sc` with a root
realization, the split central torus `CA.Vs.f : A_{R_sc} ⟶ A₀s` of
\(R_{sc}\), and `CA.τ : A_{R_sc} ⟶ A_R`). For a nonzero character `ψ` of
\(A_{R_{sc}}\), the statement is

`(∃ χ ∈ relativeRoots i₀, latticePairing A₀ χ (FLv.ν ≫ V.f) = 0 ∧ CA.τ ≫ V.f ≫ χ = ψ) ↔ ∃ χs ∈ relativeRoots CA.i₀s, CA.Vs.f ≫ χs = ψ`.

## Auxiliary results

- `Langlands.GroupScheme.mem_range_targetMapLinear_of_isRepresentedBy`: if a
  subgroup functor `F` of an affine group scheme `G` over `Spec R` is
  represented by `j : H ⟶ G`, a tangent vector of `G` (an element of
  `lieKernel G R`) whose point over the dual numbers lies in `F` is the image of
  a tangent vector of `H` under `Lie.targetMapLinear j R`.
- `Langlands.Endoscopy.Weighted.FaceLevi.isClosedSubgroup_incl`: the inclusion
  `FLv.incl : L_Q ⟶ D` is a closed subgroup, by
  `Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer` applied to
  `FLv.represents` (\(L_Q\) represents the centralizer of the cocharacter).

## The proof of `coverRestrictedRoot`

**Finiteness and smoothness.** From `CL.isCover` the groups \(D\),
\(D_{der}\) and \(D_{sc}\) are connected reductive, hence affine, smooth and
locally of finite type. `CL.d`, `CL.incl` and `FLv.incl` are monomorphisms
(they represent subgroup functors). \(L_Q\) is locally of finite type as a
closed subgroup of \(D\). \(L_{sc}\) is locally of finite type because it
represents the preimage of \(L_Q\) in \(D_{sc}\), which is also represented by
the second projection of the fibre product `pullback FLv.incl (CL.π ≫ CL.d)`;
that projection is a closed immersion as a base change of `FLv.incl`, so
`SubgroupFunctor.IsRepresentedBy.isClosedSubgroup` makes `CL.incl` a closed
subgroup.

**The two tori.** Let `t := groupHom CA.Vs.f ≫ CA.i₀s : A_{R_sc} ⟶ L_sc` and
let `c : A₀ ⟶ L_Q` be `Dynamic.torusFactor`, the factorization of `i₀`
through the centralizer \(L_Q\) (`Dynamic.torusFactor_comp`:
`c ≫ FLv.incl = i₀`). The key identity is

`t ≫ CL.πL = groupHom (CA.τ ≫ V.f) ≫ c`,

checked after composing with the monomorphism `FLv.incl`
(`FLv.represents.hom_ext`) by the chain `CA.Vs.inLevi`, `CL.commR`,
`CA.compat`, `FLv.inLevi`, `V.inLevi` and `torusFactor_comp`. Also
`(t ≫ CL.πL) ≫ FLv.incl = ((t ≫ CL.incl) ≫ CL.π) ≫ CL.d` by `CL.comm`.

**Both sides as weights.** By `mem_roots_comp_iff` (for the split tori
`Rr.split` and `CA.Vs.split`) and the key identity, the left side is
equivalent to `ψ ∈ roots (t ≫ CL.πL)`, i.e. `ψ` is a nonzero weight of
\(A_{R_{sc}}\) on `Lie(L_Q)`: here `Dynamic.mem_roots_torusFactor_iff` says that
the roots of \(A_0\) on the centralizer \(L_Q\) are the relative roots of \(D\)
pairing to zero with the cocharacter. By `mem_roots_comp_iff` (for
`CA.Rrs.split` and `CA.Vs.split`), the right side is equivalent to
`ψ ∈ roots t`, a nonzero weight of \(A_{R_{sc}}\) on `Lie(L_sc)`.

**From `L_Q` to `L_sc`.** Take a nonzero vector `Xv` of the `ψ`-weight space
of `Lie(L_Q)`. Its image in `Lie(D)` (`lieKernelHomLinear_mem_weightSpace`) is
a `ψ`-weight vector for the action through \(D_{sc}\) and \(D_{der}\); since
`ψ ≠ 0` it lies in the image of `Lie(D_der)`
(`IsDerivedSubgroup.weightSpace_le_range_targetMapLinear`), so it lifts to a
`ψ`-weight vector of `Lie(D_der)` (`Lie.exists_weightSpace_preimage`), which
lifts to a `ψ`-weight vector `W` of `Lie(D_sc)` because the central isogeny
`CL.π` is surjective on nonzero weight spaces
(`Lie.weightSpaceMap_surjective_of_centralIsogeny`). The point of `W` over the
dual numbers maps into \(L_Q\) in \(D\), so by
`mem_range_targetMapLinear_of_isRepresentedBy` applied to `CL.preimage`, `W` is
the image of a tangent vector of \(L_{sc}\), and by
`Lie.exists_weightSpace_preimage` of a `ψ`-weight vector `Y` of `Lie(L_sc)`.
If that weight space were zero, `Y = 0`, and then the image of `Xv` in
`Lie(D)` would be zero; as `Lie.targetMapLinear FLv.incl` is injective
(`Lie.targetMapLinear_injective`), `Xv = 0`, a contradiction.

**From `L_sc` to `L_Q`.** Take a nonzero vector `Y` of the `ψ`-weight space of
`Lie(L_sc)`. If the `ψ`-weight space of `Lie(L_Q)` were zero, the image of
`Y` in `Lie(L_Q)` would vanish, hence (by `CL.comm` and
`Lie.targetMapLinear_comp`) so would its image in `Lie(D)`; since `CL.d` is a
monomorphism, its image in `Lie(D_der)` vanishes. The kernel of `CL.π` is
central (`IsCentralIsogeny.isCentral_kernelι`), so
`Lie.weightSpaceMap_injective_of_central_kernel` shows that the image of `Y` in
`Lie(D_sc)` is zero, and the injectivity of `Lie.targetMapLinear CL.incl`
gives `Y = 0`, a contradiction.

The Lie kernel of `P.D` (an abbreviation of an identity component) receives its
commutative group and `F`-module structures by explicit local definitions
(`lieKernelCommGroup P.D`, `lieKernelModule P.D`), which instance search does
not find through the abbreviation.
