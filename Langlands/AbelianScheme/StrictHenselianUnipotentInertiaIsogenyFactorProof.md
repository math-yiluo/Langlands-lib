# Descent of semiabelian reduction to an isogeny factor with unipotent inertia

`Langlands.AbelianScheme.strictHenselianUnipotentInertiaIsogenyFactor` proves
`StrictHenselianUnipotentInertiaIsogenyFactorStatement` in every universe `u`.
With the strictly Henselian, unipotent inertia and isogeny-factor hypotheses
of the statement, geometric semiabelian reduction of `J` over `W'` implies
geometric semiabelian reduction of the Néron model `N` of `A` over `W`.
[Statement and source locators](StrictHenselianUnipotentInertiaIsogenyFactorStatement.md)

The proof applies `strictHenselianUnipotentInertiaIsogenyFactorReduction` to
`finiteKernelSplitSemiabelian` and `strictHenselianIsogenyFactorFiniteKernel`.
The reduction constructs the smooth relative identity component `G` of the
geometric special fibre of `N` over the algebraic closure of the residue
field of `W`. It gets commutativity from the inclusion of `G` into the
commutative fibre, quasi-compactness from the open immersion into the
Noetherian fibre, and connectedness from geometric connectedness over a field.
[Reduction](StrictHenselianUnipotentInertiaIsogenyFactorReduction.md)

`strictHenselianIsogenyFactorFiniteKernel` gives a homomorphism `ψ : G ⟶ G'`
over that algebraic closure, where `G'` admits a split semiabelian presentation
and `ψ` has finite scheme-theoretic kernel. Its proof uses unipotence to
descend compatible sequences of generic torsion points, then uses their
specializations, density in `G'`, and an image-dimension bound to prove
finiteness of the kernel.
[Finite-kernel comparison](StrictHenselianIsogenyFactorFiniteKernelProof.md)

`finiteKernelSplitSemiabelian` applies Chevalley's theorem to `G`. Every smooth
connected unipotent closed subgroup of its affine kernel maps trivially into
the abelian quotient of `G'`, so its map to `G'` factors through the split
torus. Its map to the torus is trivial by unipotence, and its induced map to
the finite kernel of `ψ` is also trivial. The affine kernel is therefore a
split torus and gives a split semiabelian presentation of `G`. The reduction
returns this presentation with the relative identity-component inclusion as
the witness for `N.HasGeometricSemiabelianReduction`.
[Reflection of split semiabelian structure](FiniteKernelSplitSemiabelianProof.md)
