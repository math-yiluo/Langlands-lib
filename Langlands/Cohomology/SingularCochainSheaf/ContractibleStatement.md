# Singular cochains of a contractible space

`ContractibleSingularCochainStatement` says that for every contractible space `Y : TopCat.{u}`,
every commutative ring `R : Type u` and every `R`-module `M : ModuleCat.{u} R`, the augmentation
`spaceAugmentation R M Y : M[0] ⟶ complex R M Y` by the constant functions is a
quasi-isomorphism. Equivalently, the singular cohomology of `Y` with coefficients in `M`, computed
by the complex of `M`-valued functions on singular simplices (module
`Langlands.Cohomology.SingularCochainSheaf.Basic`), is `M` in degree zero, given by the constant
functions, and vanishes in every positive degree.

This is the homotopy invariance of singular cohomology applied to a contraction of `Y` to a point,
together with the singular cohomology of a point. Mathlib proves the corresponding homotopy
invariance of singular chains, `TopCat.Homotopy.singularChainComplexFunctorObjMap`. The cochain
complex here is `Hom_R(C_•(Y; R), M)` written with functions, so a chain homotopy of singular
chains gives a homotopy of these cochains.

Petersen, *A remark on singular cohomology and sheaf cohomology* (arXiv:2102.06927v3), states
in §1.4 (i) (PDF p. 1) the stalk criterion of the classical comparison, and in §1.5 (PDF p. 2)
its equivalence with cohomological local connectedness as defined in §1.1. This calculation
verifies that criterion when every point has a basis of contractible neighborhoods, as
`ResolutionStatement.md` explains. Petersen's comparison (Theorem 1.2) then identifies the sheaf
cohomology of a contractible space satisfying the local hypothesis with its singular cohomology,
which this calculation also computes.
