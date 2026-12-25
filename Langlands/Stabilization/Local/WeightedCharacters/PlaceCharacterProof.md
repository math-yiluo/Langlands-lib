# Splitting the semi-global endoscopic character

`placeCharacter` proves `PlaceCharacterStatement`, the splitting calculation
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.4.7, pp. 1198–1199, (1)–(2), with the coefficient argument of
VI.4.5(i). The module imports the statement module
`Langlands.Stabilization.Local.WeightedCharacters.PlaceCharacter` and
`Langlands.Stabilization.Local.WeightedCharacters.PlaceTransferProof`, whose
theorem `placeTransfer` proves `PlaceTransferStatement`. Only the last
clause of `placeTransfer`, the identity integrated over a measure space, is
used.

## Independence of representatives

In `stable j q` every retained lift $s$ of a tuple $l$ has parent $j$.
After substituting $j$ by that parent, the integrand `term` evaluates the
restriction of $q_j$ alone. So two families with the same component $q_j$
give the same value (`stable_congr`).

## Linearity

Assume that every test converges (`Converges`). For fixed $l$ and $s$ the
integrand `term` of the transferred family is the composite of the linear
maps `transfer`, `restrict` and `SemiGlobal.evaluate`, so it is additive and
homogeneous pointwise. Integrability of the integrands of $f$ and $g$ gives
additivity of the integral by `MeasureTheory.integral_add`, and
`MeasureTheory.integral_smul` gives homogeneity (`integral_linear`).
Multiplication by a fixed scalar (`mul_linear`) and finite sums
(`sum_linear`) preserve linearity. Applied to the weights $e_s(\delta(l))$
and the sums over $l$ and $s$, this proves linearity of `transferred` at
each translate $j$ (`linear`). Applied to the weights $i(j)$ and the sum
`CentreTranslates.sum` over $j$, it proves linearity of `endoscopic`.

## Regrouping by tuples

`regroup` writes `endoscopic f` as the sum over the tuples $l$ with
$\delta(l)\neq 0$ of the slice sums
$\sum_s i(s)\,e_s(\delta(l))\int_H \mathrm{term}_{l,s}\,d\mu$. After moving
the weight $i(j)$ inside, it interchanges the sums over $j$ and $l$. For a
fixed $l$ the slice sum is regrouped by the fibres of the embedding `parent`
(`Finset.sum_fiberwise`). On the fibre over $j$ the parent of $s$ is $j$,
and the fields `bottom` and `upper` of `PlaceSlice` identify the slice
weight of $s$ with $i(j)$.

## One tuple

Fix $l$ with $\delta(l)\neq 0$ (`slice_formula`). `Compatible` rewrites the
restriction of the transferred test as the tensor product of the local
transfers applied to the constant term. By `Factors` the constant term is
the pure tensor $\otimes_v x_{v,l_v}$, which `PiTensorProduct.map_tprod`
sends to the pure tensor of the local transfers. `SemiGlobal.evaluate` is
defined by `PiTensorProduct.lift`, and `PiTensorProduct.lift.tprod`
evaluates it on this pure tensor. So for every height $h$ the integrand is
the product over places of the local values `LocalCharacter.value` at the
projections of $s$, that is, `PlaceTransfer.product` of these values. The
weighted sum `CentreTranslates.sum` of the local values over each local
support is, by definition, `LocalCharacter.endoscopic`. The integrated clause of `placeTransfer`,
applied to the slice's `PlaceTransfer` with $d=\delta(l)$ and with the
integrability supplied by `Converges`, then gives integrability of the
product of the local endoscopic characters and the identity
$$
 \sum_s i(s)\,e_s(\delta(l))\int_H \mathrm{term}_{l,s}\,d\mu
  =\delta(l)\int_H \prod_v I^{\tilde L_v,\mathcal E}(x_{v,l_v},X_v)\,d\mu.
$$

## Formula (2) and the identity term

In `factor`, the sum over all tuples in `split` is split into the tuples
with $\delta(l)\neq 0$ and those with $\delta(l)=0$
(`Fintype.sum_subtype_add_sum_subtype`). The latter terms are $0$ times an
integral and vanish without any integrability hypothesis. The former agree
with the regrouped endoscopic sum by `slice_formula`. This proves
`endoscopic f = split x`.

Finally, separate the summand of the translate $j$ in
`CentreTranslates.sum` (`Finset.add_sum_erase`). Its weight is $1$, so
`transferred f j` is `split x` minus the sum over the other translates. The
proof uses only that the weight is $1$, not that $j$ is the identity.
