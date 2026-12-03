# Algebraic and Hilbert isotypic components of the cuspidal subspace

`Langlands.Global.adelicL2CuspidalAlgebraicIsotypic` proves the exact
`AdelicL2CuspidalAlgebraicIsotypicStatement`. For an irreducible closed invariant
subspace `V` of the cuspidal subspace `S`, the sum of the algebraic copies of
`V`'s finite vectors inside the smooth finite vectors of `S` equals the finite
vectors in the sum of the unitary copies of `V` in `S`.

## Proof

Write `Fn` for `canonicalL2FiniteSubmodule hG K`, `V_fin` for `V ⊓ Fn` and
`R` for the bounded right action on `L²([G])`. Orthogonal projection onto a closed invariant subspace
commutes with `R(a)` because `R(a⁻¹)` is the adjoint of `R(a)` and also
preserves the subspace (`starProjection_apply_comm_of_adjoint_invariant`).
A bounded intertwiner preserves `Fn`. It sends the compact orbit span of a
vector onto the compact orbit span of its image (`IsFiniteVector.map`), and
any open subgroup of the finite adelic group that fixes the vector also fixes
its image. It commutes with the real Lie derivatives on smooth vectors by
`SmoothIntertwiner.lieDerivative_map`.

The compact and finite adelic factors commute. Compact translations preserve
compact finiteness, and the same open subgroup fixes the translated vector. Finite adelic
translations are compact intertwiners and preserve the smooth vectors for the
finite adelic action. For an irreducible closed invariant subspace `P`,
`adelicL2FiniteVectorSmoothness` gives archimedean smoothness on `P ⊓ Fn`.
The Lie derivatives preserve `P ⊓ Fn` by `adelicL2FiniteVectorEnveloping`
applied to the complexified Lie generators.

`canonicalFullAEL2CuspidalDiscreteDecomposition` supplies a family `A` of
pairwise orthogonal irreducible closed invariant subspaces with dense sum in
`S` and finite multiplicities. Let `A_V` consist of the members unitarily
equivalent to `V`. When `A_V` has a member `P₀`, every member is equivalent to
`P₀` by composition and `intertwining_inverse`, so `A_V` is finite by the
multiplicity bound at `P₀`.

For `P ∈ A` outside `A_V`, let `Q_P` be its orthogonal projection. For a
module `M` in the algebraic sum and its equivalence `T : M ≃ₗ[ℂ] V_fin`,
the image `Q_P(M)` lies in `P ⊓ Fn`. The kernel of `Q_P ∘ T⁻¹` is a subspace
of `V_fin`. Both spaces are stable under the compact and finite adelic actions
and the real Lie derivatives, using smoothness on `M` for the Lie
intertwining. If `Q_P` is nonzero on `M`, then the image is nonzero and the
kernel is proper. `adelicL2CuspidalAlgebraicIrreducibility` makes the image
all of `P ⊓ Fn` and the kernel zero. The resulting equivalence of finite
vectors gives a unitary equivalence of `V` and `P` by
`adelicL2CuspidalEquivalenceReflection`, contradicting `P ∉ A_V`. Thus `Q_P`
vanishes on the algebraic sum. It also vanishes on the sum of the unitary
copies of `V`, since a nonzero restriction to any such copy would be a
bounded intertwiner between irreducible unitary representations. The
normalization `exists_intertwining_linearIsometryEquiv` would then make `P`
equivalent to that copy and hence to `V`.

For `P ∈ A_V`, the unitary intertwiner `U : P ≃ₗᵢ[ℂ] V` and its inverse
extend to bounded intertwiners on `L²([G])` by precomposing with the respective
orthogonal projections. They preserve `Fn` and restrict to inverse
equivalences between `P ⊓ Fn` and `V ⊓ Fn`, intertwining the Lie derivatives
on their smooth vectors. Therefore `P ⊓ Fn` contributes to the algebraic sum.

`eq_sum_starProjection_of_dense` expresses a vector of `S` whose projections
outside `A_V` vanish as a finite sum of its projections onto `A_V`. For a
vector of `M`, these projections lie in the unitary copies of `V`, giving the
first inclusion. For a finite vector in the sum of unitary copies, the
projections are finite, so they lie in the modules `P ⊓ Fn` just constructed.
Their sum gives the other inclusion.

## Original source

Getz and Hahn, *An Introduction to Automorphic Representations* (2024),
Theorem 9.7.3, equations (9.40) and (9.42), printed pp. 265–266 (PDF
pp. 277–278). The isotypic spaces are defined on printed p. 169 (PDF p. 183).
The forward inclusion uses projection onto the cuspidal summands of
Corollary 9.1.3, printed p. 241 (PDF p. 253), and the passage between
irreducible Hilbert representations and their finite vectors in Theorems
6.6.2 and 6.6.4, printed pp. 170–172 (PDF pp. 184–186).
The reverse inclusion uses the finite multiplicity from Corollary 9.1.3.

The Lean theorem implements the number-field, orbit-smooth `L²` formulation
of (9.40). The left side uses smooth finite vectors already in the cuspidal
Hilbert subspace. The proof uses their orbit derivatives and restricts
unitary equivalences to their finite vectors. In the book the corresponding
comparison uses classical cuspidal automorphic forms, with recovery by
convolution and the passage to classical constant terms.

Registered source `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
