# Regular functions from natural coordinates, and open integrality conditions

The module `Langlands.Global.AdelicGroupCoordinateOpen` proves two general facts about affine
group schemes, used for `GL_n` and `Res_{L/K} GL_n` in
`Langlands.TraceFormula.GeneralLinearIntegralFamilyTopologyProof`.

## Yoneda's lemma for an affine group scheme

Let `R` be a commutative ring and `G : GroupScheme (Spec (CommRingCat.of R))` with
`[IsAffine G.X.left]`. Write `G(A) = G.affinePoints A` for an `R`-algebra
`A : CommAlgCat.{u} (CommRingCat.of R)`, `G.affinePointMap f` for the map on points of an algebra
homomorphism `f`, and `G.affinePointEvaluation A p a ∈ A` for the value of a regular function
`a : Γ(G.X.left, ⊤)` at `p ∈ G(A)`.

- `Langlands.GroupScheme.eq_affinePointMap_universal`: let `D = AffineCoordinateRing R G.X` and
  let `u ∈ G(D)` be the universal point, the point corresponding to the identity of `D` under
  `affineSchemePointEquiv`. Every `p ∈ G(A)` is the image of `u` under the algebra homomorphism
  `D → A` that corresponds to `p`. Proof: points are determined by the values of regular
  functions (`affinePointEvaluation_injective`); evaluation commutes with `affinePointMap`
  (`affinePointEvaluation_map`) and is computed through `affineSchemePointEquiv`
  (`affineSchemePointEquiv_evaluation`).
- `Langlands.GroupScheme.exists_regularFunction_of_natural`: given maps
  `φ A : G(A) → A` for all `R`-algebras `A` such that `φ B (G.affinePointMap f p) = f (φ A p)` for
  every algebra homomorphism `f : A ⟶ B` and every `p`, there is a regular function `a` with
  `G.affinePointEvaluation A p a = φ A p` for all `A` and `p`. Proof: take `a = φ D u`, an
  element of `D`, which is by definition the ring `Γ(G.X.left, ⊤)` of regular functions. For
  `p ∈ G(A)`, compute `G.affinePointEvaluation A p a` through `affineSchemePointEquiv`
  (`affineSchemePointEquiv_evaluation`), write `p` as the image of `u` by the previous lemma,
  and apply the naturality of `φ`.

This is the Yoneda lemma for the functor of points `A ↦ G(A)`, represented by the coordinate
ring `D`.

## Open integrality conditions on adelic points

Let `F` be a number field and `G : GroupScheme (Spec (CommRingCat.of F))`. Notation from
`Langlands.Global.AdelicGroupPoints` and `Langlands.Global.AdelicGroupLocalPoints`:
`Place F = InfinitePlace F ⊕ FinitePlace F`, `PlaceGroupPoints F G i = G(F_i)`,
`AdelicGroupPoints F G = G(𝔸_F)` and the continuous projections
`atPlace F G i : G(𝔸_F) → G(F_i)`.

`Langlands.Global.AdelicGroupPoints.isOpen_forall_atPlace_mem` takes

- subsets `U i ⊆ G(F_i)` for all places `i`, each open;
- a finite family `a : J → Γ(G.X.left, ⊤)` of regular functions such that, at all but finitely
  many finite places `v`, a point `k ∈ G(F_v)` lies in `U (.inr v)` exactly when
  `G.affinePointEvaluation (placeCompletion F (.inr v)) k (a j) ∈ v.adicCompletionIntegers F`
  for every `j`;
- an arbitrary set `T : Set (Place F)`,

and proves that `{x ∈ G(𝔸_F) | ∀ i ∉ T, atPlace F G i x ∈ U i}` is open in `G(𝔸_F)`.

Proof. Let `S` be the finite set of finite places where the description of `U` by the `a j`
fails, and `Bad` the finite set of places outside `T` that are infinite or lie in `S`. Let
`B` be the set of finite adeles `f` with `f_v ∈ O_v` at every finite place `v` with
`.inr v ∉ T` and `v ∉ S`; it is open by `RestrictedProduct.isOpen_forall_imp_mem`, since each
`O_v` is open in `F_v` (`Valued.isOpen_valuationSubring`). The set of the theorem equals the
intersection of

- the preimages `atPlace F G i ⁻¹' U i` for `i ∈ Bad`, and
- the preimages of `B` under `x ↦ (a j)(x)`, the finite-adele component of the value of
  `a j` at `x ∈ G(𝔸_F)`, for `j ∈ J`.

For the equality, the `v`-component of the value of a regular function at `x` is its value at
`atPlace F G (.inr v) x` (`atPlace_evaluation`, `adeleProjection_inr`). Each set in the
intersection is open: `atPlace` is continuous, and the value of a regular function depends
continuously on the point (`continuous_affinePointEvaluation`), as does the projection to the
finite adeles. The intersection is finite, hence open.

## Sources

This is internal content. The first part is the Yoneda lemma for the functor of points of an
affine scheme. The second part is the argument by which a restricted-product condition is open
in the topology of `G(𝔸_F)` given by the values of regular functions (compare the description
of `G(𝔸_F)` as a restricted direct product in Getz–Hahn, *An Introduction to Automorphic
Representations* (2024), §2.3, Proposition 2.3.1, printed p. 57); the Lean proof does not
follow a source.
