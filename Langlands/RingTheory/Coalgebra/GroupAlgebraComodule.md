# Comodules over a group algebra are graded

The module `Langlands.RingTheory.Coalgebra.GroupAlgebraComodule` proves that a comodule
over the group algebra \(R[M]\) splits as the direct sum of its weight submodules, that
for a comodule algebra these submodules form an algebra grading, and that for a bialgebra
\(H\) with a central bialgebra homomorphism \(r : H \to R[M]\) the comultiplication of an
element of weight \(m\) has weight \(m\) in both tensor factors. All declarations are in
the namespace `Langlands.RingTheory.GroupAlgebraComodule`; the module imports only
Mathlib.

## Conventions

\(R\) is a commutative ring and \(M\) a type. \(R[M]\) is Mathlib's
`AddMonoidAlgebra R M`, the free \(R\)-module with basis \(e^m =\)
`AddMonoidAlgebra.single m 1` for \(m \in M\), with Mathlib's coalgebra structure
\(\Delta e^m = e^m \otimes e^m\), \(\varepsilon(e^m) = 1\). This coalgebra structure uses
no structure on \(M\). The sections on algebras and bialgebras assume `[AddMonoid M]`, so
that \(R[M]\) is the monoid algebra with \(e^m e^{m'} = e^{m+m'}\), and Mathlib's
bialgebra structure on it applies.

Comodules are left comodules: a coaction on an \(R\)-module \(V\)
(`[AddCommMonoid V] [Module R V]`) is an \(R\)-linear map
\(\zeta : V \to R[M] \otimes_R V\). All tensor products are over \(R\). Among the public
declarations, decidable equality on \(M\) is assumed only for `decompose`,
`coe_decompose_apply`, `decomposition`, `isInternal`, `rTensor_weightProj_comul` and
`lTensor_weightProj_comul` (and by the two private lemmas used in the last two proofs).

## The coefficient identification

- `tensorCoeffEquiv R M V : R[M] ⊗[R] V ≃ₗ[R] (M →₀ V)` identifies a tensor with its
  coefficients: `tensorCoeffEquiv_single_tmul` sends \(r e^m \otimes x\) to the finitely
  supported function `Finsupp.single m (r • x)`; `tensorCoeffEquiv_symm_single` and
  `tensorCoeffEquiv_symm_apply` give the inverse,
  \(f \mapsto \sum_m e^m \otimes f(m)\). It is built from Mathlib's
  `AddMonoidAlgebra.coeffLinearEquiv` and `finsuppScalarLeft`.

## Comodules and weights

- `IsComodule ζ` is the conjunction of
  - `coassoc`: \(\alpha \circ (\Delta \otimes \mathrm{id}_V) \circ \zeta =
    (\mathrm{id}_{R[M]} \otimes \zeta) \circ \zeta\), where \(\alpha\) is the
    associator `TensorProduct.assoc`;
  - `counit`: \(\lambda \circ (\varepsilon \otimes \mathrm{id}_V) \circ \zeta =
    \mathrm{id}_V\), where \(\lambda : R \otimes V \cong V\) is `TensorProduct.lid`.
- `weightSubmodule ζ m` is the submodule of the \(x \in V\) with
  \(\zeta(x) = e^m \otimes x\) (`mem_weightSubmodule`), defined as the equalizer
  `LinearMap.eqLocus` of \(\zeta\) and \(x \mapsto e^m \otimes x\).
- `components ζ : V →ₗ[R] M →₀ V` is \(\zeta\) followed by `tensorCoeffEquiv`, so that
  \(\zeta(x) = \sum_m e^m \otimes x_m\) with \(x_m =\) `components ζ x m`
  (`coaction_eq_sum`). `weightProj ζ m : V →ₗ[R] V` is \(x \mapsto x_m\)
  (`weightProj_apply`).
- `components_of_mem`: for \(x\) of weight \(m\), the components of \(x\) are
  `Finsupp.single m x`; `weightProj_of_mem`: then \(x_{m'}\) is
  `Finsupp.single m x m'`, that is \(x\) if \(m' = m\) and \(0\) otherwise.

For a comodule (`hζ : IsComodule ζ`):

- `sum_components`: \(\sum_m x_m = x\), from the counit law;
- `components_apply_mem` and `weightProj_mem`: \(x_m\) lies in the weight submodule of
  weight \(m\), from coassociativity; `components_components`: the components of \(x_m\)
  are `Finsupp.single m (x_m)`.
- With `[DecidableEq M]`: `decompose hζ x` is the element \(\sum_m x_m\) of the direct
  sum \(\bigoplus_m V_m\) of the weight submodules, with `coe_decompose_apply`: its
  component at \(m\) is \(x_m\). `decomposition hζ` is the resulting
  `DirectSum.Decomposition (weightSubmodule ζ)`, and `isInternal hζ` states
  `DirectSum.IsInternal (weightSubmodule ζ)`: \(V\) is the internal direct sum of its
  weight submodules.

## Comodule algebras

Here `[AddMonoid M]`, \(A\) is an \(R\)-algebra (`[Semiring A] [Algebra R A]`) and
\(\zeta : A \to R[M] \otimes A\) is an \(R\)-algebra homomorphism, viewed as a linear map
by `ζ.toLinearMap`.

- `one_mem_weightSubmodule`: \(1\) has weight \(0\).
- `mul_mem_weightSubmodule`: if \(x\) has weight \(m\) and \(y\) weight \(m'\), then
  \(xy\) has weight \(m + m'\).
- `gradedMonoid`: the weight submodules form a `SetLike.GradedMonoid`. Together with
  `decomposition` (for a comodule) this makes \(A\) an \(M\)-graded algebra; the
  module does not bundle the two as a `GradedAlgebra` instance.
- `components_one`: the components of \(1\) are `Finsupp.single 0 1`.
- `components_mul` (for a comodule): the components of \(xy\) are
  \(\sum_{m, m'} \) `Finsupp.single (m + m') (x_m * y_{m'})`.

## Bialgebras with a central homomorphism to the group algebra

Here `[AddMonoid M]`, \(H\) is an \(R\)-bialgebra (`[Semiring H] [Bialgebra R H]`) and
`r : H →ₐc[R] AddMonoidAlgebra R M` is a bialgebra homomorphism.

- `coaction r : H →ₐ[R] R[M] ⊗[R] H` is the algebra homomorphism
  \((r \otimes \mathrm{id}_H) \circ \Delta_H\) (`coaction_apply`,
  `coaction_toLinearMap`); `isComodule_coaction`: it is a coaction, by coassociativity of
  \(\Delta_H\) and because \(r\) preserves comultiplication and counit.
- `IsCentral r` is the proposition
  \(\tau \circ (\mathrm{id}_H \otimes r) \circ \Delta_H = (r \otimes \mathrm{id}_H)
  \circ \Delta_H\) of linear maps \(H \to R[M] \otimes H\), where
  \(\tau : H \otimes R[M] \cong R[M] \otimes H\) is `TensorProduct.comm`.
- `assoc_rTensor_coaction_comul`: \(\alpha\bigl((\zeta \otimes \mathrm{id}_H)
  (\Delta_H h)\bigr) = (\mathrm{id}_{R[M]} \otimes \Delta_H)(\zeta(h))\) for
  \(\zeta = \) `coaction r`: \(\Delta_H\) is a map of comodules when \(H \otimes H\)
  carries the coaction on its first factor.

Let \(h\) have weight \(m\) for `coaction r`.

- `rTensor_coaction_comul_of_mem`: \((\zeta \otimes \mathrm{id}_H)(\Delta_H h) =
  \alpha^{-1}(e^m \otimes \Delta_H h)\).
- `lTensor_coaction_comul_of_mem` (assuming `IsCentral r`):
  \((\mathrm{id}_H \otimes \zeta)(\Delta_H h)\) is the image of
  \(e^m \otimes \Delta_H h\) under the inverse of `TensorProduct.leftComm`, which moves
  \(e^m\) into the middle factor.
- `rTensor_weightProj_comul` (with `[DecidableEq M]`): for every \(m'\),
  \((P_{m'} \otimes \mathrm{id}_H)(\Delta_H h)\) equals \(\Delta_H h\) if \(m = m'\) and
  \(0\) otherwise, where \(P_{m'} = \) `weightProj (coaction r).toLinearMap m'`.
- `lTensor_weightProj_comul` (with `[DecidableEq M]`, assuming `IsCentral r`): the same
  for \((\mathrm{id}_H \otimes P_{m'})(\Delta_H h)\).

So, for central \(r\), the comultiplication of an element of weight \(m\) has weight
\(m\) in each tensor factor, in the sense of the weight projections. Without centrality
only the statement for the first factor is proved.

## Mathematical background and sources

For an abelian group \(M\), \(R[M]\) is the coordinate ring of the diagonalizable group
\(D(M)\) over \(R\), and comodules over \(R[M]\) are representations of \(D(M)\).
SGA 3, Exposé I, 4.7.3 (pp. 30–31) writes a coaction on an \(\mathcal{O}_S\)-module
\(F\) as \(\mu(x) = \sum_m \mu_m(x) \otimes m\) and shows that it is coassociative
(CM 1) and counital (CM 2) exactly when \(\mu_m \circ \mu_{m'} = \delta_{mm'} \mu_m\)
and \(\sum_m \mu_m = \mathrm{Id}_F\): the \(\mu_m\) are pairwise orthogonal projectors
with sum the identity. Proposition 4.7.3 (p. 31) concludes that the category of
\(D_S(M)\)-modules is equivalent to that of \(M\)-graded \(\mathcal{O}_S\)-modules; the
Remark after it and Corollary 4.7.3.1 (p. 31) say that the grading of an algebra on
which \(D_S(M)\) acts by algebra automorphisms is an algebra grading.

The correspondence with this module is as follows.

- SGA 3 writes comodules with the coordinate ring on the right, \(F \to F \otimes
  \mathcal{A}(G)\); this module puts \(R[M]\) on the left, \(V \to R[M] \otimes V\).
- SGA 3 works over a base scheme \(S\) with \(M\) a commutative group; this module
  works with modules over a commutative ring \(R\) (the case \(S = \operatorname{Spec}
  R\)), and its statements on comodules and weights use no structure on \(M\).
- The projector \(\mu_m\) is `weightProj ζ m`. `sum_components` is the identity
  \(\sum_m \mu_m = \mathrm{Id}\), derived from the counit law, and
  `components_apply_mem` with `components_components` is the identity
  \(\mu_{m'} \circ \mu_m = \delta_{mm'} \mu_m\), derived from coassociativity. So the
  module proves the direction from comodules to graded modules (`decomposition`,
  `isInternal`), and from comodule algebras to graded algebras (`gradedMonoid`,
  `components_mul`); it states no equivalence of categories.
- `tensorCoeffEquiv` and `components` are the identification
  \(F \otimes \mathcal{A}(G) = \coprod_m F \otimes m\,\mathcal{O}_S\) used at the start
  of 4.7.3, written for \(R\)-modules.
- The statements about `coaction r` and `IsCentral` are derived here from the
  definitions; they are not quoted from a source.

For a commutative Hopf algebra \(H\), a bialgebra homomorphism \(r : H \to R[M]\) is a
homomorphism of group schemes \(D(M) \to \operatorname{Spec} H\), and `coaction r` is
the action of \(D(M)\) on \(H\) by translation through \(r\). In the Library,
`Langlands.GroupScheme.HopfSpecCentrality.isCentral_iff_rTensor_comul_eq` shows, for a
morphism \(\pi : A \to C\) of commutative Hopf algebras over \(R\), that the morphism of
Hopf spectra induced by \(\pi\) is central exactly when
\((\pi \otimes \mathrm{id}) \Delta a = \tau\bigl((\mathrm{id} \otimes \pi) \Delta a\bigr)\)
for all \(a\), where \(\tau\) is `TensorProduct.comm`. For an abelian group \(M\), with
\(A = H\), \(C = R[M]\) and \(\pi = r\), this is the condition `IsCentral r` evaluated at
each \(a\): `IsCentral r` says that the image of \(D(M)\) in \(\operatorname{Spec} H\) is
central. The present module does not use that theorem and states nothing about group
schemes. When the image of \(D(M)\) is central, translation by it on the left and on the
right agree, which is why both tensor factors of \(\Delta_H h\) inherit the weight of
\(h\).

The module `Langlands.CommutativeAlgebra.StronglyGraded` treats a related situation for
a commutative ring \(A\) and an abelian group \(M\): it takes a ring homomorphism
\(c : A \to A[M]\) satisfying `StronglyGraded.IsGrading c` (the coefficients of
\(c(a)\) sum to \(a\) and are homogeneous) as a hypothesis, decomposes \(A\) as a module
over its degree-zero subring and proves projectivity for strong gradings. The present
module instead derives the corresponding facts (`sum_components`,
`components_apply_mem`) from the comodule axioms, for arbitrary modules and for not
necessarily commutative algebras over \(R\), and adds the statements about bialgebras.

M. H. Weissman (*Split metaplectic groups and their L-groups*, J. reine angew. Math. 696
(2014), §3, from p. 103) defines the L-group of a split metaplectic group over a local
field \(F\) through a double twist of the Hopf algebra \(\mathcal{O}(\Gamma_F) \otimes
\mathcal{O}(\tilde G^\vee)\) of the naive L-group \(\Gamma_F \times \tilde G^\vee\)
(§3.1.3, p. 104), where \(\Gamma_F\) is the absolute Galois group of \(F\) and
\(\mathcal{O}(\Gamma_F)\) is the direct limit of the rings of \(\mathbb{Z}\)-valued
functions on its finite quotients \(\mathrm{Gal}(L/F)\) (§3.1.2, p. 103). The twisting
maps are linear maps on the coordinate ring \(\mathcal{O}(\tilde G^\vee)\) of the dual
group (§3.2, p. 105); Proposition 3.5 (p. 105) builds such a map from a function
\(\sigma(y; \gamma_1, \gamma_2)\) that is a homomorphism in \(y \in \tilde Y\) and
trivial on the coroots \(\tilde\alpha_i^\vee\), so that, as a function of \(y\), it
depends only on the image of \(y\) in the character
group \(\tilde Y / \langle \tilde\alpha_i^\vee \rangle\) of the centre
\(Z(\tilde G^\vee)\) (§3.1.1, p. 103). The weight gradings of this module are a way to
express such twists through a central diagonalizable subgroup of the dual group.

Sources:

- `sga3-expose-i-demazure-gille-polo-2024`: M. Demazure, Exposé I, *Structures
  algébriques. Cohomologie des groupes*, in SGA 3, Tome I, reedition by P. Gille and
  P. Polo (Documents Mathématiques 7, SMF 2011, corrected version October 2024), file
  `Exp1-13oct24.pdf`, SHA-256
  `d078c08e00c69fb13f92ee1ae83915a4f8cea0694e6490e0fd5b898a8366cdad`; 4.7.3 (pp. 30–31),
  Proposition 4.7.3, the Remark after it and Corollary 4.7.3.1 (p. 31). Page numbers of
  the reedition equal PDF page numbers in this file.
- `weissman-2014-split-metaplectic-groups`: M. H. Weissman, *Split metaplectic groups
  and their L-groups*, J. reine angew. Math. 696 (2014), 89–141, SHA-256
  `52b8015c678377f6f0d2e9d9995558ba8a77a8fc870bce5c252c0decb1db78b3`; §3.1.1–§3.1.3
  (pp. 103–104), §3.2 and Proposition 3.5 (p. 105). Printed page numbers; the PDF page
  is the printed page minus 88.

## Proofs

- `sum_components` applies the counit law to \(\zeta(x) = \sum_m e^m \otimes x_m\) and
  uses \(\varepsilon(e^m) = 1\).
- `components_apply_mem` applies coassociativity to \(\zeta(x)\): the left side is
  \(\sum_m e^m \otimes e^m \otimes x_m\) and the right side
  \(\sum_m e^m \otimes \zeta(x_m)\); comparing coefficients of \(e^m\) through
  `tensorCoeffEquiv` gives \(\zeta(x_m) = e^m \otimes x_m\).
- `decomposition`: the left inverse is `sum_components`; the right inverse is proved by
  induction on the direct sum element, using `components_of_mem` on each summand.
- `mul_mem_weightSubmodule` uses that \(\zeta\) is multiplicative and
  \(e^m e^{m'} = e^{m+m'}\); `components_mul` expands \(x\) and \(y\) by
  `sum_components` and applies `components_of_mem` to each product \(x_m y_{m'}\).
- `isComodule_coaction` and `assoc_rTensor_coaction_comul` are pointwise computations
  with Mathlib's `Coalgebra.coassoc_apply`, `TensorProduct.map_map_assoc`,
  `LinearMap.rTensor_comp_apply` and `LinearMap.lTensor_comp_rTensor`, together with
  `CoalgHomClass.map_comp_comul` and `CoalgHomClass.counit_comp` for \(r\).
- `lTensor_coaction_comul_of_mem` rewrites \((\mathrm{id} \otimes \zeta) \circ \Delta\) by
  coassociativity as \(\alpha \circ ((\mathrm{id} \otimes r) \otimes \mathrm{id}) \circ
  (\Delta \otimes \mathrm{id}) \circ \Delta\), replaces \((\mathrm{id} \otimes r)\Delta\)
  by \(\tau^{-1} \zeta\) using `IsCentral`, and then applies
  `rTensor_coaction_comul_of_mem`; a private lemma checks the resulting identity of
  rearrangements on pure tensors.
- `rTensor_weightProj_comul` and `lTensor_weightProj_comul` factor \(P_{m'}\) as
  \(\zeta\) followed by the coefficient at \(m'\) and apply the two previous results;
  two private lemmas evaluate the coefficient on \(\alpha^{-1}(e^m \otimes t)\) and on the
  `leftComm` rearrangement by induction on \(t\).
