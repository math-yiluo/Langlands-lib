# Invariant direct summands of varying rank

`Langlands.Grassmannian.InvariantSummand.ProjectiveStatement` is a finite-dimensional
geometric statement motivated by Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §3.1, printed p. 39 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
There the affine Grassmannian of framed torsors on noetherian affine tests is
presented by projective schemes with closed transitions, and the general linear
case on field points is identified with lattices. The statement here isolates
an auxiliary finite-dimensional construction. In a finite window of Laurent
coefficients multiplication by the parameter becomes a matrix, and imposing
smaller coordinate bounds gives two inclusions of submodules. The construction
allows an arbitrary matrix. It makes no identification of lattices with torsors.

## The functor

For a field `k : Type u`, finite `I : Type` and `T : Matrix I I k`, `Point T A`
consists of submodules `U` of `I → A` with projective quotient and stable under
left multiplication on column vectors by the coefficientwise image of `T`.
The quotient is automatically finite. Projectivity splits the quotient map,
so this condition allows ranks varying on the components of `Spec A`.
`functor T` acts on `CommAlgCat.{u} k` by `map T`. Its underlying submodule is
`extend` along the ring map, the span of all coefficientwise images (`map_val`).
No nontriviality, reducedness, connectedness or finiteness condition is imposed
on the test algebra. Decidable equality on the finite index type is used to
write the coordinate vectors and matrices.

`exists_projection` subtracts a section times the quotient map from the identity
to obtain an idempotent matrix `E` with column module `U`. Conversely
`projective_cols` uses the complementary projection to split the quotient.
`mem_cols`, `cols_le_iff` and `stable_cols_iff` express membership, inclusion
and stability by fixed-vector or matrix equations. Since taking columns commutes
with extension (`extend_cols`), these equations prove preservation of the point
conditions and give the identity and composition laws.

`coord A W` is the span of the standard vectors indexed by `W : Set I`.
It is the column module of the coordinate projector `mask A W` and commutes
with extension. `Bounded T W V A` imposes `coord A W ≤ U ≤ coord A V`.
`mapBounded` is the restriction of `map` by monotonicity of extension.
There is no assumption that `W` is contained in `V`.

## Representation

`Test p A` is the type of morphisms from `Spec A` over `Spec k` to the scheme
with structure morphism `p`. The statement asks for a natural equivalence
of `Point T` with these affine tests and an immersion into a finite-dimensional
projective space over `k` which is closed and commutes with the structure maps.
For every pair of coordinate subsets it also asks for a closed immersion into
that same representing scheme whose affine points naturally identify with
`Bounded`. Composition with the immersion must be the forgetful inclusion
under these equivalences. This module defines the functor and states the
representation theorem.
