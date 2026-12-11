# Valuations of scalars at the quadratic factors of a similitude model

The module `Langlands.BaseChange.Unitary.SimilitudeScalarValuation` shows that an element of
a nonarchimedean local field `F` of characteristic zero keeps its normalized valuation at
every quadratic factor of a similitude model over an unramified étale `F`-algebra.

## Results on unramified unitary data

For `D : UnramifiedUnitaryDatum n` and an index `w` fixed by the involution `bar`:

- `continuous_fixedConj` and `continuous_fixedConj_symm`: the field automorphism
  `D.fixedConj w h` of `B_w` and its inverse are continuous.
- `coefficientConjugation_apply_of_fixed`: the coefficient conjugation at `w` is
  `D.fixedConj w h` applied to the coordinate at `w`.
- `continuous_ringEquiv_cast`: transport of coordinates along an equality of indices is
  continuous for indexed topologies.

## Results on similitude models

For a similitude model `C` over a commutative topological ring `S` and a fixed index `w`:

- `SimilitudeModel.exists_scalar_eq_single`: an element `k` of `B_w` fixed by
  `fixedConj w h`, extended by zero at the other indices, is the scalar of some `s : S`.
- `SimilitudeModel.fixedConj_scalar`: the coordinate at `w` of a scalar is fixed by
  `fixedConj w h`.

Now let `P : UnramifiedEtaleCoordinates F` with `L = ∏_j L_j`, and let `C` be a similitude
model over `L`:

- `SimilitudeModel.scalarAt w : L →+* B_w` is the scalar map followed by evaluation at `w`.
- `SimilitudeModel.exists_scalarAt_single_one`: some idempotent `e_j = (0, …, 1, …, 0)` of
  `L` maps to `1` in `B_w`. A ring map from a finite product of fields to a field factors
  through one factor.
- `SimilitudeModel.scalarFactor w j hj : L_j →+* B_w` is the restriction of `scalarAt w` to
  that factor. By `SimilitudeModel.scalarAt_eq_scalarFactor`, `scalarAt w x` depends only on
  the coordinate `x_j`.
- `SimilitudeModel.discreteValuation_scalar_algebraMap`: for `x : F` and `w` fixed,
  `(C.unitary.localData w).discreteValuation (C.scalar (algebraMap F L x) w)` equals
  `(LocalFieldData.ofInstances F).discreteValuation x`.

## Proof of the valuation statement

Let `c = fixedConj w h` and let `K` be its fixed field, with the local field structure
`fixedFieldLocalData`. The fixed field contains an element of order one, because the datum
is unramified at `w`. The map `scalarFactor` takes values in `K`. It is surjective onto `K`
by `exists_scalar_eq_single`, so it is a ring isomorphism `ψ : L_j ≃ K`. It is continuous,
and so is its inverse, because the scalar map is a closed embedding and `K` carries the
subspace topology. A homeomorphic ring isomorphism of local fields preserves normalized
valuations (`LocalField.normalizedMultiplicativeValuation_map`). The valuation of `K` is
the restriction of that of `B_w` (`fixedFieldLocalData_discreteValuation`). The valuation of
`L_j` restricts to that of `F`, because `P` is unramified (`UnramifiedEtaleCoordinates`,
field `unramified`).
