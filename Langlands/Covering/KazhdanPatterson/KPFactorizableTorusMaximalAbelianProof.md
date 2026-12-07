# The restricted product of local maximal abelian subgroups is maximal abelian: proof

The module `Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianProof` proves
`Langlands.KazhdanPatterson.KPFactorizableTorusMaximalAbelianStatement` (module
`Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianStatement`) as the theorem

`Langlands.KazhdanPatterson.kpFactorizableTorusMaximalAbelian : KPFactorizableTorusMaximalAbelianStatement.{u, w}`.

The statement says: for every number field `K`, every `n` with `[NeZero n]`, every `r`, every
commutative group `A`, every restricted-product cocycle
`D : RestrictedProductCocycleData (adelicTameLinearLevel kpNumberFieldIntegralRings (kpNumberFieldTamePlaces n) r) A`
and every family `H v` of subgroups of the local covers with `IsKPLocalMaximalAbelianFamily D H`,

`kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (kpAdelicLocalProduct D H) = kpAdelicLocalProduct D H`,

that is, the subgroup `H̃_{*,𝔸}` of the elements of the adelic cover with every local component in
`H v` is a maximal abelian subgroup of the preimage `H̃_𝔸` of the adelic diagonal torus. This is
the assertion of Kazhdan and Patterson, §II.1, p. 107. The theorem uses only the first three
conditions of `IsKPLocalMaximalAbelianFamily` (every `H v` lies in the local torus preimage, is
commutative and is maximal among the commutative subgroups of it); the condition at almost all
places is not needed. The axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Declarations

All in the namespace `Langlands.KazhdanPatterson`. `D` is as above and `v` ranges over the places
`KTheory.NumberFieldPlace K`.

- `mem_range_diagonalMatrixUnits_iff`: for a commutative ring `R` and a finite index type, an
  invertible matrix `g` lies in the range of `GroupScheme.GeneralLinear.diagonalMatrixUnits R`
  exactly when `g i j = 0` for all `i ≠ j`. For the converse, the diagonal entry `g i i` is a unit
  with inverse `(g⁻¹) i i`, because only the term `k = i` survives in the sums
  `(g g⁻¹) i i = ∑ₖ g i k (g⁻¹) k i` and `(g⁻¹ g) i i = ∑ₖ (g⁻¹) i k g k i`.
- `mem_kpAdelicTorusPreimage_iff`: `x ∈ kpAdelicTorusPreimage D` exactly when, for every place
  `v`, the component `x.right v ∈ GL_r(K_v)` lies in the range of `diagonalMatrixUnits`. The entry
  `(i, j)` of `kpNumberFieldAdelicProjection D x` is the image under the ring isomorphism
  `kpNumberFieldAdeleEquiv` of the restricted family of the entries `(x.right v) i j`
  (`kpNumberFieldAdelicProjection_apply`, `kpNumberFieldAdelicLinearHomeomorph_apply`,
  `adelicLinearOfRestricted_apply`). So it vanishes exactly when every local entry vanishes, and
  the claim follows from `mem_range_diagonalMatrixUnits_iff` over `𝔸_K` and over each `K_v`.
- `mem_kpLocalTorusPreimage_iff`: `x ∈ kpLocalTorusPreimage D v` exactly when `x.right` lies in the
  range of `diagonalMatrixUnits` (by definition).
- `kpAdelicLocalProduct_le_kpAdelicTorusPreimage`: if `H v ≤ kpLocalTorusPreimage D v` for every
  `v`, then `kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D`. For `x = D.coverMap y` the
  component `x.right v` is `(y v).right` (`coverMap_right_apply`), and `y v ∈ H v` is in the local
  torus preimage.
- `kpAdelicLocalProduct_commute`: if every `H v` is commutative, any two elements of
  `kpAdelicLocalProduct D H` commute. They are `D.coverMap y` and `D.coverMap z` with `y`, `z`
  restricted families with components in `H`; `y z = z y` componentwise, and `D.coverMap` is a
  homomorphism.
- `localEmbedding_mem_kpAdelicLocalProduct`: for `m ∈ H v`, `D.localEmbedding v m` lies in
  `kpAdelicLocalProduct D H`; it is the image under `D.coverMap` of the family
  `RestrictedProduct.mulSingle D.liftedLevel v m`, equal to `m` at `v` and to `1` elsewhere.
- `coverMap_conj_localEmbedding`: for a restricted family `y`,
  `D.coverMap y * D.localEmbedding v m * (D.coverMap y)⁻¹ = D.localEmbedding v (y v * m * (y v)⁻¹)`,
  because `y * mulSingle v m * y⁻¹ = mulSingle v (y v * m * (y v)⁻¹)` componentwise.
- `kpAdelicTorusPreimage_inf_centralizer_kpAdelicLocalProduct`: the equation of the statement for
  given `D` and `H`; `kpFactorizableTorusMaximalAbelian` applies it.

## The proof of the equation

Write `S = kpAdelicLocalProduct D H`. The proof shows the two inclusions.

- **`S ≤ H̃_𝔸 ⊓ centralizer S`.** `S ≤ H̃_𝔸` is
  `kpAdelicLocalProduct_le_kpAdelicTorusPreimage`, and `S ≤ centralizer S` is
  `kpAdelicLocalProduct_commute`.
- **`H̃_𝔸 ⊓ centralizer S ≤ S`.** Let `t ∈ H̃_𝔸` commute with every element of `S`. By
  `coverMap_surjective` (the set of places is nonempty), `t = D.coverMap y` for a restricted family
  `y`, and it suffices to show `y v ∈ H v` for every place `v`.
  1. `y v` lies in the local torus preimage, by `mem_kpAdelicTorusPreimage_iff` and
     `mem_kpLocalTorusPreimage_iff`.
  2. `y v` commutes with every `m ∈ H v`. The element `D.localEmbedding v m` lies in `S`
     (`localEmbedding_mem_kpAdelicLocalProduct`), so it commutes with `t`, and
     `coverMap_conj_localEmbedding` gives
     `D.localEmbedding v (y v * m * (y v)⁻¹) = t * D.localEmbedding v m * t⁻¹ = D.localEmbedding v m`.
     As `D.localEmbedding v` is injective (`localEmbedding_injective`),
     `y v * m * (y v)⁻¹ = m`.
  3. The set `insert (y v) (H v)` consists of pairwise commuting elements (by 2 and the
     commutativity of `H v`), so the subgroup `H'` it generates is commutative
     (`Subgroup.isMulCommutative_closure`). `H'` lies in the local torus preimage (by 1 and
     `H v ≤ kpLocalTorusPreimage D v`) and contains `H v`. The maximality condition of
     `IsKPLocalMaximalAbelianFamily` gives `H' ≤ H v`, hence `y v ∈ H v`.

So `t = D.coverMap y` with `y` in `kpRestrictedLocalSubgroup D H`, that is, `t ∈ S`.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1,
  p. 107 (PDF p. 74): "This `H̃_{*,𝔸}` is a second maximal abelian subgroup of `H̃_𝔸`", stated
  without proof. Registered source `kazhdan-patterson-1984-metaplectic-forms`.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

The argument above is the one outlined in the Markdown page of
`Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianStatement`; the lemmas on
diagonal matrices and the componentwise description of `H̃_𝔸` are derived for this proof.
