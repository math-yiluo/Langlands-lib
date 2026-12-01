# Proof: a quasi-split completion splits at every place above

The module `Langlands.Shimura.Unitary.QuasiSplitIsSplitAt` proves
`QuasiSplitIsSplitAtStatement.{u, v, w}`, defined in the module
`Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement`, as the theorem
`Langlands.Shimura.FiniteUnitary.quasiSplitIsSplitAt`, for all universes `u`, `v`, `w`
of the two fields and the algebra. No hypothesis is added to the statement.

## The statement

Let `E` be a totally real number field, `K` a totally complex number field quadratic
over `E`, `A` a ring that is an `E`-algebra and a `K`-algebra with the scalar tower
`E → K → A`, and `D : CentralSimpleUnitaryData E K A n`. Let `v` be a finite place of
`E` at which `D` is the maximal-Witt model (`IsQuasiSplitAt D.toSecondKindInvolution n v`):
there is an `E_v`-algebra isomorphism `e : E_v ⊗_E A ≅ M_n(E_v ⊗_E K)` sending the image
of each `z ∈ E_v ⊗_E K` (under `localCenterMap`) to the scalar matrix `z`, and carrying
the involution to the maximal-Witt adjoint. Then for every finite place `w` of `K`
above `v`, `IsSplitAt K A w n` holds: there is a `K_w`-algebra isomorphism
`K_w ⊗_K A ≅ M_n(K_w)`.

The proof uses only the centre compatibility of `e`, not the involution clause of
`IsQuasiSplitAt`. The argument does not use that `E` is totally real, that `K` is
totally complex or that `[K : E] = 2`.

## The evaluation of the completed centre

`completedCenterMap E K v w : E_v ⊗_E K → K_w` (module
`Langlands.Shimura.Unitary.FiniteScalarExtension`) sends `s ⊗ k` to the product of the
image of `s` under the completion map `E_v → K_w` with `k`.

- `completedCenterMap_eq_finiteTensorMap_apply` proves, for any extension `K/E` of
  number fields, that `completedCenterMap E K v w z` is the `w` coordinate of
  `finiteTensorMap v z`, where `finiteTensorMap v : E_v ⊗_E K → ∏_{w' | v} K_{w'}` is
  the canonical map of the module `Langlands.Global.AdelicFunctoriality.Norm`. Both
  sides agree on pure tensors by definition, and both are additive. (The Library lemma
  `completedCenterMap_eq_finiteTensorMap_of_liesOver` of the module
  `Langlands.Shimura.Unitary.HarrisCMCompositeSplitCenterProof` is the same identity
  for an intermediate field of a CM field; the version here has no such hypotheses.)
- `completedCenterMap_surjective` proves that `completedCenterMap E K v w` is
  surjective. The Library theorem `finiteTensorMap_surjective` (module
  `Langlands.Global.AdelicFunctoriality.FiniteComparisonReduction`) states that
  `finiteTensorMap v` is surjective; a preimage of the family that is `y` at `w` and
  zero elsewhere (`Pi.single`) is a preimage of `y` under the `w` coordinate.

## The map to the matrix algebra

Write `f = completedCenterMap E K v w`. The proof builds:

1. the ring map `ψ : A → M_n(K_w)`, `ψ a = f(e(1 ⊗ a))`, where `f` is applied to each
   entry (`AlgHom.mapMatrix`);
2. `ψ` as a `K`-algebra map `φ`. For `k ∈ K`, `1 ⊗ k ∈ E_v ⊗_E A` is the image of
   `1 ⊗ k ∈ E_v ⊗_E K` under `localCenterMap`, so `e` sends it to the scalar matrix
   `1 ⊗ k`, and `f(1 ⊗ k)` is the image of `k` in `K_w` (`completedCenterMap_tmul`).
   Hence `φ k` is the scalar matrix of `k`, which is `algebraMap K (M_n(K_w)) k`;
3. the `K_w`-algebra map `Φ : K_w ⊗_K A → M_n(K_w)`, `Φ(t ⊗ a) = t · φ(a)`, by
   `Algebra.TensorProduct.lift`, since scalars commute with every matrix.

The identity `Φ(toCompletedAlgebra E K A v w x) = f(e(x))` holds for every
`x ∈ E_v ⊗_E A`, where `toCompletedAlgebra E K A v w : E_v ⊗_E A → K_w ⊗_K A` is the
comparison map of `FiniteScalarExtension`. It is additive in `x`, and for a pure tensor
`s ⊗ a = s · (1 ⊗ a)` both sides are the image of `s ∈ E_v` in `K_w`, a scalar, times
`φ(a)`: on the left by the definition of `toCompletedAlgebra` and `Φ`, on the right
because `e` and the entrywise `f` are `E_v`-algebra maps, and the scalar tower
`E_v → K_w → M_n(K_w)` identifies the two scalar actions.

## Bijectivity

`Φ` is surjective. Given a matrix `M ∈ M_n(K_w)`, choose a preimage under `f` of each
entry (`Function.surjInv` of `completedCenterMap_surjective`), giving a matrix
`N ∈ M_n(E_v ⊗_E K)` with `f(N) = M` entrywise. Then
`Φ(toCompletedAlgebra E K A v w (e⁻¹ N)) = f(N) = M`.

Both sides have dimension `n²` over `K_w`: `Module.finrank_baseChange` gives
`dim_{K_w} (K_w ⊗_K A) = dim_K A`, which is `n²` by `D.dimension`, and
`Module.finrank_matrix` gives `n · n` for the matrix algebra. A surjective linear map
between spaces of the same finite dimension is injective
(`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`), so `Φ` is an algebra
isomorphism (`AlgEquiv.ofBijective`), which is `IsSplitAt K A w n`.

## Relation to the usual argument

The page `HarrisEvenOnePlaceDatumStatement.md` sketches the usual argument: the
completed centre `E_v ⊗_E K` is the product of the completions `K_w` over the places
`w | v`, and the centre-compatible isomorphism restricts to each factor. The Lean proof
does not build the product decomposition as an isomorphism. It uses only that each
coordinate `E_v ⊗_E K → K_w` is surjective, and replaces the restriction to a factor by
the dimension count above.
