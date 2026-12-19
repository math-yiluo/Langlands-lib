# Root realizations from a Weyl-invariant Euclidean structure

Source: the normalization of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, Math. Ann. 343 (2009), §1, p. 120: a positive definite form on
the real cocharacters, invariant under the Weyl group, makes the relative
roots a root system. The proofs here are the standard computations for a
root datum with an invariant form.

Let `i : A.toGrp ⟶ G` be a split torus of a group scheme over a field `k`,
with `[Mono i.hom.hom.left]`, and let `emb : V A →ₗ[ℝ] E` be an injective
linear map from \(\mathbb R\otimes X_*(A)\) to a finite-dimensional real inner
product space `E`. The module builds a `RootRealization i R` (from
`Langlands.Endoscopy.Weighted.CentralizerRealization`) on the subspace
`range emb`, under the hypothesis that the inner product is invariant under
the normalizer:

`hinv : ∀ (n : normalizerPoints i) (v w : V A), ⟪emb (normalizerAction i n v), emb (normalizerAction i n w)⟫ = ⟪emb v, emb w⟫`.

## Root sets

- `isRootSet_of_unit_signed`: a finite set of unit vectors, closed under
  negation, any two of which are orthogonal or equal up to sign, is an
  `IsRootSet`.
- `isRootSet_union`: the union of two mutually orthogonal root sets is a root
  set.
- `isRootSet_signed`: the vectors \(\pm b_j\) of an orthonormal family form a
  root set.

## Cocharacters and character vectors

- `realCocharacter_linearMap_ext`: two real-linear maps on
  \(\mathbb R\otimes X_*(A)\) agreeing at every `1 ⊗ ν` are equal;
  `span_one_tmul_eq_top`: the `1 ⊗ ν` span \(\mathbb R\otimes X_*(A)\).
- `eval_sub_zsmul`: \(\langle\chi-m\psi,v\rangle=\langle\chi,v\rangle-m\langle\psi,v\rangle\).
- `inner_eq_of_inner_tmul`, `eq_of_inner_tmul`: inner products against
  `range emb` are determined by their values at the `emb (1 ⊗ ν)`; two vectors
  of `range emb` with the same such values are equal.
- `charVector emb hemb χ` is the vector of `range emb` representing evaluation
  at the character `χ` (the Riesz representative, through
  `InnerProductSpace.toDual`): `inner_charVector` gives
  `⟪charVector emb hemb χ, emb v⟫ = eval A χ v`. `charVector_mem` (it lies in
  `range emb`), `eq_charVector` (it is the only vector of `range emb` with
  these inner products) and `charVector_sub_zsmul`
  (`charVector (χ - m • ψ) = charVector χ - m • charVector ψ`) follow.

## Coroots and integrality

From here on `D : RelativeRootReflectionData i` and `hA : IsSplitTorus A.toGrp`.

- `normalizerAction_inv_representative`: the inverse of the representative
  `D.representative α` acts on real cocharacters by
  \(v\mapsto v-\langle\alpha,v\rangle\alpha^\vee\). Proof: both sides have the
  same evaluation at every character, by `D.action` and
  `eval_normalizer_smul`, and characters separate points of a split torus
  (`Langlands.BruhatTits.Cartan.eq_zero_of_eval_eq_zero`).
- `coroot_vector`: under `hinv`, the image of the coroot is
  \(2a/\langle a,a\rangle\), where \(a\) is `charVector emb hemb α`. Proof: the
  representative sends \(\alpha^\vee\) to \(-\alpha^\vee\) (as
  \(\langle\alpha,\alpha^\vee\rangle=2\)); invariance of the inner product
  under it gives \(\langle\alpha,v\rangle\langle y,y\rangle=2\langle y,\mathrm{emb}\,v\rangle\)
  for \(y=\mathrm{emb}\,\alpha^\vee\) and all `v`, so
  \(\langle y,y\rangle a=2y\); pairing with \(a\) gives
  \(\langle y,y\rangle\langle a,a\rangle=4\), hence the formula.
- `latticePairing_coroot`: \(\langle\chi,\alpha^\vee\rangle=2\langle\chi,\alpha\rangle/\langle\alpha,\alpha\rangle\)
  for the vectors `charVector emb hemb χ` and `charVector emb hemb α`.
- `isRootSet_charVectors`: the vectors of the relative roots form a root set:
  they are nonzero (\(\langle\alpha,\alpha^\vee\rangle=2\)), the reflection in
  \(a\) maps the vector of \(b\) to the vector of the Weyl image of \(b\)
  (`D.action`, `weylAction_mapsTo_relativeRoots`), and the Cartan numbers are
  the integers \(\langle b,\alpha^\vee\rangle\).

## Padding and the realization

- `padBasis emb` is the standard orthonormal basis of
  \((\mathrm{range}\ \mathrm{emb})^\perp\) and `padRoots emb` the set of the
  \(\pm\) basis vectors; `orthonormal_padBasis`, `padRoots_mem_orthogonal` and
  `span_padRoots` (their span is the orthogonal complement) are its
  properties.
- `mem_leviSpaceOf_iff_inner`, `mem_centralSpace_iff_inner`: membership in
  `leviSpaceOf R p` and `centralSpace R` in terms of inner products with the
  roots.
- `RootRealization.subtorusSpace_eq_map`: for a realization whose vectors are
  `Rr.vector ν = emb (1 ⊗ ν)`, the subtorus space of `f : S ⟶ A` is the image
  under `emb` of the range of `cocharacterMapReal f`.

**`exists_rootRealization`.** For `hemb : Function.Injective emb`, a split
torus `A`, finitely many relative roots, reflection data `D` and `hinv`, there
are `R : Finset E` and `Rr : RootRealization i R` such that

- `Rr.vector ν = emb (1 ⊗ ν)` for every cocharacter `ν`;
- `IsRootSet R` and `Rr.RealizesReflections`;
- for every `h₀`, `leviSpaceOf R (emb h₀)` is the image under `emb` of
  `rootAnnihilator A {χ | χ ∈ relativeRoots i ∧ eval A χ h₀ = 0}`;
- `centralSpace R` is the image under `emb` of
  `relativeCentralDirections i`.

Proof: `R` is `padRoots emb` together with the vectors `charVector emb hemb χ`
of the relative roots, `Rr.space` is `range emb` with the equivalence
`LinearEquiv.ofInjective emb hemb`, and `Rr.pad` is `padRoots emb`. The two
parts are orthogonal root sets (`isRootSet_signed`, `isRootSet_charVectors`,
`isRootSet_union`). A root of `R` inside `range emb` is a relative root
vector, and the inverse of `D.representative α` realizes its reflection
(`normalizerAction_inv_representative`, `coroot_vector`). A vector orthogonal
to the roots vanishing at `emb h₀` is orthogonal to the pad roots, hence lies
in `range emb` (`span_padRoots`, `Submodule.orthogonal_orthogonal`), and is
then killed by the relative roots vanishing at `h₀`; the converse holds since
`range emb` is orthogonal to the pad roots. The central space is the flat of
`emb 0`.
