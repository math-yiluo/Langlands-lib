# The induced `κ`-operator is nonzero

Module `Langlands.BaseChange.InducedKappaIntertwinerNonzero`.

`inducedKappaIntertwiner_ne_zero`: for admissible representations `π_i` of the blocks and
`κ`-intertwiners `A_i` (`IsKappaIntertwiner`, so `A_i ≠ 0`), the operator
`A(f)(g) = κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))` of the normalized product induction
(`inducedKappaIntertwiner`) is nonzero.

Proof:

- Choose `v_i` with `A_i v_i ≠ 0`. Then `(A₁ ⊗ ⋯ ⊗ A_r)(v₁ ⊗ ⋯ ⊗ v_r) = A₁ v₁ ⊗ ⋯ ⊗ A_r v_r ≠ 0`
  (`RankinSelberg.HighlyRamified.tprod_ne_zero_of_ne_zero`).
- The inducing representation of the normalized induction is admissible, hence smooth
  (`AllField.Parabolic.leviInflationAdmissibility`, `isAdmissible_twist_iff`). So some smooth
  induced function has value `v₁ ⊗ ⋯ ⊗ v_r` at `1` (`Induction.exists_valueSubrep_eval`).
- Its image under the operator has value `A₁ v₁ ⊗ ⋯ ⊗ A_r v_r` at `1`
  (`eval_inducedKappaIntertwiner`).
