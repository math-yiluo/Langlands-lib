# Local data of a summand of the supercuspidal division class

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalLocalData` proves local facts
about closed subrepresentations `T` of the canonical quotient `L²` of the unit group of a
central algebra `A` over a number field, and about their projections onto the members of a
Hilbert sum.

## Declarations

- `finiteAlgebraLocalChartContinuousEquiv_apply`: the chart of a local model `B` of `E_v ⊗ A`
  sends a local point to the image under the algebra chart of the corresponding unit of
  `E_v ⊗ A` (true by definition).
- `isJacquetLanglandsPair_of_isDivisionLocalTransfer`: if `τ` is a division local transfer of
  `π` at `v` (`IsDivisionLocalTransfer`), then for every local model `Δ` of `E_v ⊗ A` with chart
  `t`, the representation `π` of `GL_{r+1}(E_v)` and `τ` transported to `Δˣ` form a
  Jacquet–Langlands pair, for the local-field structure `CompletionPadic.topologicalData v`
  (used from the start). `IsDivisionLocalTransfer` supplies a local model `Δ'` with a chart `t'`
  existentially; the proof pulls the transported division representation back along the units
  map of `t.symm.trans t' : Δ ≃ₐ Δ'` by `IsJacquetLanglandsPair.comp_algEquiv`.
- `norm_eq_one_of_isFiniteConstituent`: if an element of the local group at a finite place acts
  by the scalar `c` on a nonzero vector of a finite constituent of `T`, then `‖c‖ = 1`, since the
  right translations are isometries of `L²`.
- `starProjection_injective_of_ne_zero`: the orthogonal projection onto an invariant closed
  subspace `W` of a closed irreducible invariant subspace `P` is injective on `P` as soon as it
  is nonzero on `P` (its kernel in `P` is a closed invariant subspace).
- `le_of_starProjection_eq_zero`: in a Hilbert sum `(W i)`, a subspace on which the projections
  onto all `W i` with `i ≠ i₀` vanish lies in `W i₀`.
- `exists_equiv_of_isFiniteConstituent`: a finite constituent of `T` at `v` is equivalent to the
  component at `v` of every member `W i` of the Hilbert sum onto which the projection is
  injective on `T`.
- `isFiniteConstituent_of_starProjection_ne_zero`: a nonzero closed `T` that projects injectively
  onto an irreducible member `W` with factorization data has the component of `W` at every
  finite place as a finite constituent.
- `exists_isFiniteConstituent`: a closed irreducible `T` has an irreducible admissible finite
  constituent at every finite place (apply the previous item to a member onto which `T`
  projects injectively, `exists_summand_starProjection_injective`).
