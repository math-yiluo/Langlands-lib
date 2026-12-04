# Degree-zero complexes of integral lattices

Let `ℓ` be a prime, `E` a finite subextension of `ℚ̄_ℓ/ℚ_ℓ` with ring of integers `𝒪_E`
and residue field `κ_E`, and `X` a scheme. Let `M` be a module over the condensed ring
of `𝒪_E` on the pro-étale site of `X` that is pro-étale locally free of finite rank,
that is, free of finite rank on the members of a pro-étale cover. Finite-rank local
freeness makes `M` constructible and flat, so `integralLatticeComplex` places `M` in
degree zero as a bounded constructible complex. Since `M` is flat, the derived extension
of scalars of this complex is computed by ordinary extension of scalars of `M`.

`integralLatticeRationalizationIso` treats rational coefficients and assumes that `X`
is quasi-compact and quasi-separated, as the bounded constructible `ℚ̄_ℓ`-complexes
`lisseComplex ℓ X F` do. Transitivity of derived scalar extension identifies extension
along `𝒪_E → ℚ̄_ℓ` with the composite through `E`. Hence, for such `X`, an
identification of the ordinary scalar extension of `M` to `ℚ̄_ℓ` with the condensed
module of a lisse sheaf `F` identifies the rationalization of the lattice complex with
`lisseComplex ℓ X F`.

`integralLatticeResidueIso` treats the residue field `κ_E`, with no hypothesis on `X`.
There the coefficient map `𝒪_E → κ_E` is not flat, but `M` is. The isomorphism
identifies the derived reduction of the lattice complex with the degree-zero complex of
the ordinary residue sheaf, after applying the exact functor from residue module objects
to pro-étale sheaves of modules. `integralLatticeEtaleReductionIso` adds an
identification of that residue sheaf with the pro-étale comparison of an étale sheaf `B`.
It then identifies the derived reduction with the comparison of `B` in degree zero.
