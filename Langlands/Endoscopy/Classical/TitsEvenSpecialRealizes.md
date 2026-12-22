# Weyl integrals on `SO_{2m+2}` moved to the matrix model

Module: `Langlands.Endoscopy.Classical.TitsEvenSpecialRealizes`, namespace
`Langlands.Endoscopy.ClassicalTits.Even`.

## Setting

As in the module `TitsEvenSpecialPullback`, `special m d` is the identity component
`SO_{2m+2}(F)` of `O_{2m+2}(F)` and `points m d` is the matrix model of quasi-split `SO_{2m+2}`.
`specialEquiv F m d : special m d ≃ₜ* points m d` is the identity on matrices. For a flag `s`,
`specialTransport_symm s` carries the standard parabolic `standardParabolic F (stableFlag s)` of
the matrix model onto `specialParabolic fullParabolicStatement s`, along
`(specialEquiv F m d).symm`. Both groups are nonarchimedean and locally compact by the scoped
instances of `TitsEvenFullTopology` and `EvenOrthogonalJacquetCell`.

`u` is a Weyl lift from `specialParabolic fullParabolicStatement s` to itself, and
`u.transport (specialTransport_symm s) (specialTransport_symm s)` is the lift moved to the matrix
model. `μ` is a measure on the Weyl quotient of `u`, and `ν` a measure on the Weyl quotient of the
moved lift that `u.transportQuotient` carries to `μ`.

## Declarations

Each declaration is the general result of `GenericIntertwining.RealizesTransport` or
`Tempered.WeylLineTransport` for `t = specialTransport_symm s`.

- `specialRealizes_transport s hq hT`: if `T` is given by the Weyl integral of `u` for `μ`, then
  the moved operator `u.transportOperator _ _ π T` on the matrix model is given by the Weyl
  integral of the moved lift for `ν` (`Lift.Realizes.transport`).
- `specialTransportOperator_eq_of_realizes s hq hcofinal hπ hT hR`: suppose the restricted
  inducing representation is smooth and the Levi of `standardParabolic F (stableFlag s)` has
  arbitrarily small compact open subgroups. Then an operator `R` on the matrix model given by the
  Weyl integral of the moved lift for `ν` is the moved operator
  (`Lift.transportOperator_eq_of_realizes`).
- `specialWeylLine_transport_zero_eq s hq hS hz₀ h0 hr hR hT hπ hcofinal hL hlifts`: consider a
  line `z ↦ π z` of representations of the Levi of `specialParabolic fullParabolicStatement s`.
  The hypotheses are:
  - `R` is a `Tempered.WeylLine` for `u` and `μ`, with subgroup `K` of `special m d`, point `z₀`,
    set `S` and scalar `r`;
  - `T` is a `Tempered.WeylLine` for the moved lift and `ν` on the restricted line, with a
    subgroup `L` of `points m d` that `(specialEquiv F m d).symm` carries into `K`, and the same
    `z₀`, `S` and `r`;
  - `S` is preconnected and contains `z₀` and `0`;
  - `r` does not vanish in a punctured neighbourhood of `z₀`;
  - `hπ` and `hcofinal` are as above at `0`;
  - every section for `π 0` is the value at `0` of a flat family for `K`.

  Then `T 0` is the moved operator of `R 0` (`Tempered.WeylLine.transport_zero_eq`).
