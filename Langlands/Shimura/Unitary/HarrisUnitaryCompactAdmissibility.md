# Compact admissibility for the Harris norm-one group

`Langlands.Shimura.harrisUnitary_isAdmissible` establishes compact admissibility for a
strongly continuous irreducible unitary representation of the actual Harris norm-one group.

For a signature matrix `J` and a group element `g`, the form-preservation equation gives
`J g* J = g⁻¹`. Hence the group is closed under the ordinary adjoint. For `q = g g*`, the
same equation gives `J q J = q⁻¹`. The positive matrices `J √q J` and `(√q)⁻¹` have the
same square, so the positive square-root uniqueness theorem equates them. Thus `p = √q`
preserves the form, and `k = p⁻¹ g` is both in the signature group and ordinarily unitary.
The resulting factorization has `g k* = p` positive definite. The image is closed by the
form-preservation equation, which also supplies an inverse for each solution.

The norm-one group is the product of these signature groups. The block-diagonal embedding
carries their polar decompositions to a polar decomposition with the standard adjoint.
The preimage of the standard unitary group is `harrisUnitaryK`, because ordinary unitarity
of a block-diagonal matrix is ordinary unitarity of every block.
`hasIsotypicPolynomialIdentities_of_isStarPolar` supplies polynomial identities for the compact
types. `isotypicPolynomialIdentityAdmissibility` uses the identities to bound the dimensions of
the isotypic subspaces, and `finiteIsotypicAdmissibility` gives finite-dimensional intertwiner
spaces for each continuous finite-dimensional representation of the compact group.

The argument implements the admissibility consequence of A. W. Knapp, *Representation Theory
of Semisimple Groups: An Overview Based on Examples*, Princeton University Press, 1986,
Theorem 8.1 and its proof, printed pp. 205–207 (PDF pp. 219–221). The retained source is
`knapp-1986-representation-theory-semisimple-groups`, SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
